/*
 * Zstandard-style LZ77 Hash-Chain + Finite State Entropy (tANS) Benchmark
 *
 * Deterministic LZ77 hash-chain match finder, Zstd-style sequence code splitting,
 * Finite State Entropy (tANS) probability normalization, table building, reverse
 * bitstream encoding, full round-trip decoding verification, and FNV-1a checksums.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BLOCK_LEN 32768
#define HASH_BITS 12
#define HASH_SIZE (1 << HASH_BITS)
#define HASH_MASK (HASH_SIZE - 1)
#define WIN_SIZE 4096
#define WIN_MASK (WIN_SIZE - 1)
#define MAX_CHAIN 16
#define MIN_MATCH 3
#define MAX_MATCH 130
#define LIT_LOG 10
#define SEQ_LOG 8

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

static void iv_init(IntVec *v, int cap) {
    v->len = 0;
    v->cap = cap > 0 ? cap : 16;
    v->data = (int *)malloc((size_t)v->cap * sizeof(int));
    if (!v->data) exit(2);
}

static void iv_push(IntVec *v, int val) {
    if (v->len >= v->cap) {
        v->cap = v->cap * 2;
        v->data = (int *)realloc(v->data, (size_t)v->cap * sizeof(int));
        if (!v->data) exit(2);
    }
    v->data[v->len++] = val;
}

static void iv_free(IntVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static int highbit(int x) {
    int b = 0;
    while (x >= 2) {
        x >>= 1;
        b++;
    }
    return b;
}

static uint32_t fnv1a_update(uint32_t h, const int *buf, int len) {
    for (int i = 0; i < len; i++) {
        h ^= (uint32_t)(buf[i] & 255);
        h *= 16777619u;
    }
    return h;
}

static const char *phrase_at(int p) {
    switch (p) {
        case 0: return "{\"svc\":\"zstd_fse\",\"lvl\":\"INFO\",\"lat_us\":";
        case 1: return "    frame_hdr { magic=0xFD2FB528, fse_log=10, seq=";
        case 2: return "    lz77_match: win=4096, chain=16, min=3, id=";
        case 3: return "    if (state >= min_state_plus) { emit_bits(nb); }\n";
        case 4: return "    struct FseState { sym: int, nb: int, base: int }\n";
        case 5: return "    loop i { while i < len; h' = fnv_step(h, x); }\n";
        case 6: return "    status=OK region=us-west-2 shard=00";
        default: return "    checksum=fnv1a32 roundtrip=ok pad=0000\n";
    }
}

static void generate_block(int *out, int n, int block_id) {
    int len = 0;
    int64_t seed = 2463534242LL + (int64_t)block_id * 104729LL;
    while (len < n) {
        int64_t s1 = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        const char *ph = phrase_at((int)(s1 % 8));
        int plen = (int)strlen(ph);
        for (int j = 0; j < plen && len < n; j++) {
            out[len++] = (unsigned char)ph[j];
        }
        int64_t s2 = (s1 * 1103515245LL + 12345LL) % 2147483647LL;
        int mode = (int)(s2 % 10);
        if (mode < 5) {
            int cnt = 3 + (int)(s2 % 6);
            int64_t sd = s2;
            for (int k = 0; k < cnt && len < n; k++) {
                sd = (sd * 1103515245LL + 12345LL) % 2147483647LL;
                out[len++] = 48 + (int)(sd % 10);
            }
            seed = sd;
        } else if (mode < 8) {
            int cnt = 2 + (int)(s2 % 7);
            for (int k = 0; k < cnt && len < n; k++) {
                out[len++] = 32;
            }
            seed = s2;
        } else {
            int64_t sn = (s2 * 1103515245LL + 12345LL) % 2147483647LL;
            if (len < n) out[len++] = 128 + (int)(sn % 64);
            seed = sn;
        }
        if (len < n) out[len++] = 10;
    }
}

static int lz_hash(int b0, int b1, int b2) {
    uint32_t v = (uint32_t)((b0 * 31 + b1) * 31 + b2);
    return (int)(((uint32_t)(v * 2654435761u) >> 20) & HASH_MASK);
}

typedef struct {
    IntVec lits;
    IntVec ll_codes;
    IntVec ml_codes;
    IntVec of_codes;
    IntVec eb_bytes;
} LzStreams;

static void write_bits(IntVec *out, uint64_t *buf, int *cnt, int val, int nb) {
    if (nb <= 0) return;
    *buf |= ((uint64_t)val) << (*cnt);
    *cnt += nb;
    while (*cnt >= 8) {
        iv_push(out, (int)(*buf & 255u));
        *buf >>= 8;
        *cnt -= 8;
    }
}

static void lz77_compress(const int *src, int n, LzStreams *st) {
    int head[HASH_SIZE];
    int prev[WIN_SIZE];
    for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
    for (int i = 0; i < WIN_SIZE; i++) prev[i] = -1;

    uint64_t eb_buf = 0;
    int eb_cnt = 0;
    int pos = 0;
    int lit_start = 0;

    while (pos < n) {
        int best_len = 0;
        int best_dist = 0;
        if (pos + MIN_MATCH <= n) {
            int h = lz_hash(src[pos], src[pos + 1], src[pos + 2]);
            int cand = head[h];
            int probes = 0;
            int max_l = n - pos;
            if (max_l > MAX_MATCH) max_l = MAX_MATCH;
            while (cand >= 0 && pos - cand <= WIN_SIZE && probes < MAX_CHAIN) {
                if (src[cand] == src[pos] && src[cand + 1] == src[pos + 1] &&
                    src[cand + 2] == src[pos + 2]) {
                    int ml = 3;
                    while (ml < max_l && src[cand + ml] == src[pos + ml]) ml++;
                    if (ml > best_len) {
                        best_len = ml;
                        best_dist = pos - cand;
                        if (best_len == max_l) break;
                    }
                }
                cand = prev[cand & WIN_MASK];
                probes++;
            }
            prev[pos & WIN_MASK] = head[h];
            head[h] = pos;
        }

        if (best_len >= MIN_MATCH) {
            int ll = pos - lit_start;
            for (int k = lit_start; k < pos; k++) iv_push(&st->lits, src[k]);

            int ll_c, ll_eb, ll_ev;
            if (ll < 16) {
                ll_c = ll;
                ll_eb = 0;
                ll_ev = 0;
            } else {
                int hb = highbit(ll);
                ll_c = 12 + hb;
                ll_eb = hb;
                ll_ev = ll - (1 << hb);
            }
            int m = best_len - MIN_MATCH;
            int ml_c, ml_eb, ml_ev;
            if (m < 16) {
                ml_c = m;
                ml_eb = 0;
                ml_ev = 0;
            } else {
                int hb = highbit(m);
                ml_c = 12 + hb;
                ml_eb = hb;
                ml_ev = m - (1 << hb);
            }
            int ohb = highbit(best_dist);
            int of_c = ohb;
            int of_eb = ohb;
            int of_ev = best_dist - (1 << ohb);

            iv_push(&st->ll_codes, ll_c);
            iv_push(&st->ml_codes, ml_c);
            iv_push(&st->of_codes, of_c);
            write_bits(&st->eb_bytes, &eb_buf, &eb_cnt, ll_ev, ll_eb);
            write_bits(&st->eb_bytes, &eb_buf, &eb_cnt, ml_ev, ml_eb);
            write_bits(&st->eb_bytes, &eb_buf, &eb_cnt, of_ev, of_eb);

            for (int p = pos + 1; p < pos + best_len && p + MIN_MATCH <= n; p++) {
                int hp = lz_hash(src[p], src[p + 1], src[p + 2]);
                prev[p & WIN_MASK] = head[hp];
                head[hp] = p;
            }
            pos += best_len;
            lit_start = pos;
        } else {
            pos++;
        }
    }
    for (int k = lit_start; k < n; k++) iv_push(&st->lits, src[k]);
    if (eb_cnt > 0) iv_push(&st->eb_bytes, (int)(eb_buf & 255u));
}

static void fse_normalize(const int *syms, int n, int alpha, int table_log, int *norm) {
    int freq[256];
    int m = 1 << table_log;
    for (int s = 0; s < alpha; s++) {
        freq[s] = 0;
        norm[s] = 0;
    }
    if (n <= 0) return;
    for (int i = 0; i < n; i++) freq[syms[i]]++;

    int sum_n = 0;
    int max_s = 0;
    int max_f = -1;
    for (int s = 0; s < alpha; s++) {
        if (freq[s] > max_f) {
            max_f = freq[s];
            max_s = s;
        }
        if (freq[s] > 0) {
            int v = (int)(((int64_t)freq[s] * (int64_t)m) / (int64_t)n);
            norm[s] = v > 0 ? v : 1;
            sum_n += norm[s];
        }
    }
    if (sum_n < m) {
        norm[max_s] += (m - sum_n);
    } else {
        while (sum_n > m) {
            int bs = 0;
            int bn = 0;
            for (int s = 0; s < alpha; s++) {
                if (norm[s] > bn) {
                    bn = norm[s];
                    bs = s;
                }
            }
            norm[bs]--;
            sum_n--;
        }
    }
}

static void fse_spread(const int *norm, int alpha, int table_log, int *table_sym) {
    int m = 1 << table_log;
    int mask = m - 1;
    int step = (m >> 1) + (m >> 3) + 3;
    int pos = 0;
    for (int s = 0; s < alpha; s++) {
        for (int k = 0; k < norm[s]; k++) {
            table_sym[pos] = s;
            pos = (pos + step) & mask;
        }
    }
}

static void fse_encode(
    const int *syms, int n, int alpha, int table_log, const int *norm, IntVec *out
) {
    if (n <= 0) return;
    int m = 1 << table_log;
    int table_sym[1024];
    int state_table[1024];
    int cumul[257];
    int next_slot[256];
    int delta_nb[256];
    int delta_find[256];

    fse_spread(norm, alpha, table_log, table_sym);
    cumul[0] = 0;
    for (int s = 0; s < alpha; s++) {
        cumul[s + 1] = cumul[s] + norm[s];
        next_slot[s] = cumul[s];
    }
    for (int u = 0; u < m; u++) {
        int s = table_sym[u];
        state_table[next_slot[s]++] = m + u;
    }
    for (int s = 0; s < alpha; s++) {
        if (norm[s] == 0) {
            delta_nb[s] = 0;
            delta_find[s] = 0;
        } else {
            int max_b = table_log - highbit(norm[s]);
            int min_sp = norm[s] << max_b;
            delta_nb[s] = (max_b << 16) - min_sp;
            delta_find[s] = cumul[s] - norm[s];
        }
    }

    uint64_t bit_buf = 0;
    int bit_cnt = 0;
    int state = m;
    for (int i = n - 1; i >= 0; i--) {
        int s = syms[i];
        int nb = (state + delta_nb[s]) >> 16;
        int low = state & ((1 << nb) - 1);
        write_bits(out, &bit_buf, &bit_cnt, low, nb);
        state = state_table[delta_find[s] + (state >> nb)];
    }
    write_bits(out, &bit_buf, &bit_cnt, state - m, table_log);
    write_bits(out, &bit_buf, &bit_cnt, 1, 1);
    if (bit_cnt > 0) iv_push(out, (int)(bit_buf & 255u));
}

static int read_bits_at(const int *bytes, int len, int bpos, int nb) {
    if (nb <= 0) return 0;
    int bi = bpos >> 3;
    int bo = bpos & 7;
    int b0 = bi < len ? bytes[bi] : 0;
    int b1 = (bi + 1) < len ? bytes[bi + 1] : 0;
    int b2 = (bi + 2) < len ? bytes[bi + 2] : 0;
    int w = b0 | (b1 << 8) | (b2 << 16);
    return (w >> bo) & ((1 << nb) - 1);
}

static int fse_decode(
    const int *bytes, int blen, int alpha, int table_log, const int *norm, int count, IntVec *out
) {
    if (count <= 0) return 0;
    if (blen <= 0) return 1;
    int m = 1 << table_log;
    int table_sym[1024];
    int dec_sym[1024];
    int dec_nb[1024];
    int dec_base[1024];
    int sym_next[256];

    fse_spread(norm, alpha, table_log, table_sym);
    for (int s = 0; s < alpha; s++) sym_next[s] = norm[s];
    for (int u = 0; u < m; u++) {
        int s = table_sym[u];
        int ns = sym_next[s]++;
        int nb = table_log - highbit(ns);
        dec_sym[u] = s;
        dec_nb[u] = nb;
        dec_base[u] = (ns << nb) - m;
    }

    int last_b = bytes[blen - 1];
    if (last_b <= 0) return 1;
    int bpos = (blen - 1) * 8 + highbit(last_b);
    bpos -= table_log;
    int state = read_bits_at(bytes, blen, bpos, table_log);
    for (int i = 0; i < count; i++) {
        int s = dec_sym[state];
        int nb = dec_nb[state];
        int base = dec_base[state];
        iv_push(out, s);
        bpos -= nb;
        int low = read_bits_at(bytes, blen, bpos, nb);
        state = base + low;
    }
    return bpos == 0 ? 0 : 1;
}

static void lz77_decompress(
    const IntVec *lits, const IntVec *ll_c, const IntVec *ml_c, const IntVec *of_c,
    const IntVec *eb_bytes, IntVec *out
) {
    int li = 0;
    int fpos = 0;
    int nseq = ll_c->len;
    for (int i = 0; i < nseq; i++) {
        int lc = ll_c->data[i];
        int ll = lc;
        if (lc >= 16) {
            int eb = lc - 12;
            int ev = read_bits_at(eb_bytes->data, eb_bytes->len, fpos, eb);
            fpos += eb;
            ll = (1 << eb) + ev;
        }
        int mc = ml_c->data[i];
        int ml = mc + MIN_MATCH;
        if (mc >= 16) {
            int eb = mc - 12;
            int ev = read_bits_at(eb_bytes->data, eb_bytes->len, fpos, eb);
            fpos += eb;
            ml = (1 << eb) + ev + MIN_MATCH;
        }
        int oc = of_c->data[i];
        int ev = read_bits_at(eb_bytes->data, eb_bytes->len, fpos, oc);
        fpos += oc;
        int dist = (1 << oc) + ev;

        for (int k = 0; k < ll; k++) iv_push(out, lits->data[li++]);
        int base = out->len - dist;
        for (int k = 0; k < ml; k++) iv_push(out, out->data[base + k]);
    }
    while (li < lits->len) iv_push(out, lits->data[li++]);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int *orig = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    if (!orig) return 2;

    int64_t tot_orig = 0, tot_comp = 0, tot_lits = 0, tot_seqs = 0;
    int64_t tot_fse_lit = 0, tot_fse_seq = 0, tot_eb = 0, tot_mm = 0;
    uint32_t h_orig = 2166136261u, h_comp = 2166136261u, h_dec = 2166136261u;

    for (int b = 0; b < scale; b++) {
        generate_block(orig, BLOCK_LEN, b);
        LzStreams st;
        iv_init(&st.lits, BLOCK_LEN / 2);
        iv_init(&st.ll_codes, BLOCK_LEN / 8);
        iv_init(&st.ml_codes, BLOCK_LEN / 8);
        iv_init(&st.of_codes, BLOCK_LEN / 8);
        iv_init(&st.eb_bytes, BLOCK_LEN / 4);
        lz77_compress(orig, BLOCK_LEN, &st);

        int n_lit[256], n_ll[32], n_ml[32], n_of[16];
        fse_normalize(st.lits.data, st.lits.len, 256, LIT_LOG, n_lit);
        fse_normalize(st.ll_codes.data, st.ll_codes.len, 32, SEQ_LOG, n_ll);
        fse_normalize(st.ml_codes.data, st.ml_codes.len, 32, SEQ_LOG, n_ml);
        fse_normalize(st.of_codes.data, st.of_codes.len, 16, SEQ_LOG, n_of);

        IntVec c_lit, c_ll, c_ml, c_of;
        iv_init(&c_lit, st.lits.len + 16);
        iv_init(&c_ll, st.ll_codes.len + 16);
        iv_init(&c_ml, st.ml_codes.len + 16);
        iv_init(&c_of, st.of_codes.len + 16);
        fse_encode(st.lits.data, st.lits.len, 256, LIT_LOG, n_lit, &c_lit);
        fse_encode(st.ll_codes.data, st.ll_codes.len, 32, SEQ_LOG, n_ll, &c_ll);
        fse_encode(st.ml_codes.data, st.ml_codes.len, 32, SEQ_LOG, n_ml, &c_ml);
        fse_encode(st.of_codes.data, st.of_codes.len, 16, SEQ_LOG, n_of, &c_of);

        IntVec d_lit, d_ll, d_ml, d_of, dec;
        iv_init(&d_lit, st.lits.len);
        iv_init(&d_ll, st.ll_codes.len);
        iv_init(&d_ml, st.ml_codes.len);
        iv_init(&d_of, st.of_codes.len);
        iv_init(&dec, BLOCK_LEN);

        int err = 0;
        err += fse_decode(c_lit.data, c_lit.len, 256, LIT_LOG, n_lit, st.lits.len, &d_lit);
        err += fse_decode(c_ll.data, c_ll.len, 32, SEQ_LOG, n_ll, st.ll_codes.len, &d_ll);
        err += fse_decode(c_ml.data, c_ml.len, 32, SEQ_LOG, n_ml, st.ml_codes.len, &d_ml);
        err += fse_decode(c_of.data, c_of.len, 16, SEQ_LOG, n_of, st.of_codes.len, &d_of);
        lz77_decompress(&d_lit, &d_ll, &d_ml, &d_of, &st.eb_bytes, &dec);

        int mm = err;
        if (dec.len != BLOCK_LEN) {
            mm++;
        } else {
            for (int i = 0; i < BLOCK_LEN; i++) {
                if (dec.data[i] != orig[i]) mm++;
            }
        }

        tot_orig += BLOCK_LEN;
        tot_lits += st.lits.len;
        tot_seqs += st.ll_codes.len;
        tot_fse_lit += c_lit.len;
        tot_fse_seq += c_ll.len + c_ml.len + c_of.len;
        tot_eb += st.eb_bytes.len;
        tot_comp += c_lit.len + c_ll.len + c_ml.len + c_of.len + st.eb_bytes.len;
        tot_mm += mm;

        h_orig = fnv1a_update(h_orig, orig, BLOCK_LEN);
        h_comp = fnv1a_update(h_comp, c_lit.data, c_lit.len);
        h_comp = fnv1a_update(h_comp, c_ll.data, c_ll.len);
        h_comp = fnv1a_update(h_comp, c_ml.data, c_ml.len);
        h_comp = fnv1a_update(h_comp, c_of.data, c_of.len);
        h_comp = fnv1a_update(h_comp, st.eb_bytes.data, st.eb_bytes.len);
        h_dec = fnv1a_update(h_dec, dec.data, dec.len);

        iv_free(&st.lits); iv_free(&st.ll_codes); iv_free(&st.ml_codes);
        iv_free(&st.of_codes); iv_free(&st.eb_bytes);
        iv_free(&c_lit); iv_free(&c_ll); iv_free(&c_ml); iv_free(&c_of);
        iv_free(&d_lit); iv_free(&d_ll); iv_free(&d_ml); iv_free(&d_of);
        iv_free(&dec);
    }

    free(orig);
    printf("zstd_fse_compress scale=%d blocks=%d orig_bytes=%lld comp_bytes=%lld\n",
           scale, scale, (long long)tot_orig, (long long)tot_comp);
    printf("lz77 lits=%lld seqs=%lld fse_lit=%lld fse_seq=%lld extra_bytes=%lld\n",
           (long long)tot_lits, (long long)tot_seqs, (long long)tot_fse_lit,
           (long long)tot_fse_seq, (long long)tot_eb);
    printf("verify mismatches=%lld h_orig=%08x h_comp=%08x h_dec=%08x\n",
           (long long)tot_mm, h_orig, h_comp, h_dec);
    return (tot_mm == 0 && h_orig == h_dec) ? 0 : 1;
}
