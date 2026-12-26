/*
 * comp_bwt_mtf_rle.c — Reversible Burrows-Wheeler Transform + Move-To-Front +
 * Bijective Zero-Run RLE Block Compressor & Round-Trip Verifier (C99).
 *
 * Compiles with: gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror comp_bwt_mtf_rle.c -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_BLOCKS 24
#define BLOCK_LEN 8192
#define BLOCK_MASK 8191
#define NUM_SYMS 256
#define M31 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define SEED_BASE 271828183LL
#define SEED_STRIDE 1013904223LL

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_MUL + LCG_INC) & M31;
}

static uint64_t fnv_u8(uint64_t h, int v) {
    return (h ^ (uint64_t)(v & 255)) * 0x00000100000001b3ULL;
}

static uint64_t fnv_i32(uint64_t h, int v) {
    h = fnv_u8(h, v & 255);
    h = fnv_u8(h, (v >> 8) & 255);
    h = fnv_u8(h, (v >> 16) & 255);
    h = fnv_u8(h, (v >> 24) & 255);
    return h;
}

static int write_str(int *buf, int pos, const char *s) {
    int i = 0;
    while (s[i] != '\0' && pos < BLOCK_LEN) {
        buf[pos++] = (unsigned char)s[i++];
    }
    return pos;
}

static int write_dec3(int *buf, int pos, int v) {
    if (pos < BLOCK_LEN) buf[pos++] = 48 + (v / 100) % 10;
    if (pos < BLOCK_LEN) buf[pos++] = 48 + (v / 10) % 10;
    if (pos < BLOCK_LEN) buf[pos++] = 48 + v % 10;
    return pos;
}

static void gen_log_block(int *raw, int64_t seed) {
    static const char *lvl[4] = {"INFO", "WARN", "DBUG", "STAT"};
    static const char *op[4] = {"BWT_ENC", "MTF_RUN", "RLE_PKT", "VER_CRC"};
    int64_t s = seed;
    int pos = 0;
    int seq = 0;
    while (pos < BLOCK_LEN) {
        s = lcg_next(s);
        int lv = (int)((s >> 16) & 3);
        s = lcg_next(s);
        int o = (int)((s >> 16) & 3);
        s = lcg_next(s);
        int lat = (int)((s >> 12) % 997);
        pos = write_str(raw, pos, "[");
        pos = write_str(raw, pos, lvl[lv]);
        pos = write_str(raw, pos, "] seq=");
        pos = write_dec3(raw, pos, seq % 1000);
        pos = write_str(raw, pos, " op=");
        pos = write_str(raw, pos, op[o]);
        pos = write_str(raw, pos, " us=");
        pos = write_dec3(raw, pos, lat);
        pos = write_str(raw, pos, " ok=1\n");
        seq++;
    }
}

static void gen_dna_block(int *raw, int64_t seed) {
    static const int bases[4] = {'A', 'C', 'G', 'T'};
    static const char *motifs[4] = {"ACGTACGT", "TATATATA", "GCGCGCGC", "AATTGGCC"};
    int64_t s = seed;
    int pos = 0;
    while (pos < BLOCK_LEN) {
        s = lcg_next(s);
        int pick = (int)((s >> 16) & 7);
        if (pick < 3) {
            pos = write_str(raw, pos, motifs[pick]);
        } else if (pick == 3) {
            pos = write_str(raw, pos, motifs[3]);
        } else {
            int k;
            for (k = 0; k < 4 && pos < BLOCK_LEN; k++) {
                s = lcg_next(s);
                raw[pos++] = bases[(s >> 18) & 3];
            }
        }
    }
}

static void gen_code_block(int *raw, int64_t seed) {
    static const char *lines[8] = {
        "local step(x: int) -> int {\n",
        "    if x < limit { acc = acc + x; }\n",
        "    else { acc = acc + 1; }\n",
        "    while i < blk_len;\n",
        "    sa_cur = bitAnd(sa_cur + step, 8191);\n",
        "    mtf_out = mtf_encode(bwt_buf);\n",
        "    rle_len = rle_encode(mtf_out);\n",
        "    acc\n}\n"
    };
    int64_t s = seed;
    int pos = 0;
    while (pos < BLOCK_LEN) {
        s = lcg_next(s);
        int idx = (int)((s >> 16) & 7);
        pos = write_str(raw, pos, lines[idx]);
    }
}

static void gen_mixed_block(int *raw, int64_t seed) {
    int64_t s = seed;
    int pos = 0;
    int i;
    for (i = 0; i < NUM_SYMS && pos < BLOCK_LEN; i++) {
        raw[pos++] = i;
    }
    while (pos < BLOCK_LEN) {
        s = lcg_next(s);
        int kind = (int)((s >> 16) & 3);
        s = lcg_next(s);
        int val = (int)((s >> 14) & 255);
        int run = (kind == 0) ? (4 + (int)((s >> 8) & 15)) : (1 + (int)((s >> 8) & 3));
        int k;
        for (k = 0; k < run && pos < BLOCK_LEN; k++) {
            raw[pos++] = (kind == 0) ? (val & 31) : val;
        }
    }
}

static void generate_block(int *raw, int blk_idx) {
    int64_t seed = (SEED_BASE + (int64_t)blk_idx * SEED_STRIDE) & M31;
    int prof = blk_idx & 3;
    if (prof == 0) {
        gen_log_block(raw, seed);
    } else if (prof == 1) {
        gen_dna_block(raw, seed);
    } else if (prof == 2) {
        gen_code_block(raw, seed);
    } else {
        gen_mixed_block(raw, seed);
    }
}

typedef struct {
    int sa[BLOCK_LEN];
    int sa2[BLOCK_LEN];
    int rk[BLOCK_LEN];
    int rk2[BLOCK_LEN];
    int cnt[BLOCK_LEN];
} BwtScratch;

static int bwt_encode(
    const int *raw,
    int *bwt,
    BwtScratch *sc,
    int *rounds_out
) {
    int i;
    int classes = NUM_SYMS;
    for (i = 0; i < NUM_SYMS; i++) sc->cnt[i] = 0;
    for (i = 0; i < BLOCK_LEN; i++) sc->cnt[raw[i]]++;
    for (i = 1; i < NUM_SYMS; i++) sc->cnt[i] += sc->cnt[i - 1];
    for (i = BLOCK_LEN - 1; i >= 0; i--) {
        int c = raw[i];
        sc->cnt[c]--;
        sc->sa[sc->cnt[c]] = i;
    }
    sc->rk[sc->sa[0]] = 0;
    classes = 1;
    for (i = 1; i < BLOCK_LEN; i++) {
        if (raw[sc->sa[i]] != raw[sc->sa[i - 1]]) classes++;
        sc->rk[sc->sa[i]] = classes - 1;
    }

    int rounds = 0;
    int step = 1;
    while (step < BLOCK_LEN && classes < BLOCK_LEN) {
        rounds++;
        for (i = 0; i < BLOCK_LEN; i++) {
            sc->sa2[i] = (sc->sa[i] - step) & BLOCK_MASK;
        }
        for (i = 0; i < classes; i++) sc->cnt[i] = 0;
        for (i = 0; i < BLOCK_LEN; i++) sc->cnt[sc->rk[sc->sa2[i]]]++;
        for (i = 1; i < classes; i++) sc->cnt[i] += sc->cnt[i - 1];
        for (i = BLOCK_LEN - 1; i >= 0; i--) {
            int p = sc->sa2[i];
            int r = sc->rk[p];
            sc->cnt[r]--;
            sc->sa[sc->cnt[r]] = p;
        }
        sc->rk2[sc->sa[0]] = 0;
        int nclasses = 1;
        for (i = 1; i < BLOCK_LEN; i++) {
            int cur = sc->sa[i];
            int prev = sc->sa[i - 1];
            int cur2 = (cur + step) & BLOCK_MASK;
            int prev2 = (prev + step) & BLOCK_MASK;
            if (sc->rk[cur] != sc->rk[prev] || sc->rk[cur2] != sc->rk[prev2]) {
                nclasses++;
            }
            sc->rk2[cur] = nclasses - 1;
        }
        for (i = 0; i < BLOCK_LEN; i++) sc->rk[i] = sc->rk2[i];
        classes = nclasses;
        step <<= 1;
    }

    int primary = 0;
    for (i = 0; i < BLOCK_LEN; i++) {
        int p = sc->sa[i];
        if (p == 0) primary = i;
        bwt[i] = raw[(p - 1) & BLOCK_MASK];
    }
    *rounds_out = rounds;
    return primary;
}

static int mtf_encode(const int *bwt, int *mtf) {
    int tbl[NUM_SYMS];
    int i, j;
    int zeros = 0;
    for (i = 0; i < NUM_SYMS; i++) tbl[i] = i;
    for (i = 0; i < BLOCK_LEN; i++) {
        int c = bwt[i];
        int pos = 0;
        while (tbl[pos] != c) pos++;
        mtf[i] = pos;
        if (pos == 0) {
            zeros++;
        } else {
            for (j = pos; j > 0; j--) tbl[j] = tbl[j - 1];
            tbl[0] = c;
        }
    }
    return zeros;
}

static int rle_encode(
    const int *mtf,
    int *rle,
    int *zero_runs_out,
    int *max_zrun_out
) {
    int out_len = 0;
    int zruns = 0;
    int max_zr = 0;
    int i = 0;
    while (i < BLOCK_LEN) {
        if (mtf[i] == 0) {
            int run = 0;
            while (i < BLOCK_LEN && mtf[i] == 0) {
                run++;
                i++;
            }
            zruns++;
            if (run > max_zr) max_zr = run;
            while (run > 0) {
                run--;
                rle[out_len++] = run & 1;
                run >>= 1;
            }
        } else {
            rle[out_len++] = mtf[i] + 1;
            i++;
        }
    }
    *zero_runs_out = zruns;
    *max_zrun_out = max_zr;
    return out_len;
}

static int rle_decode(const int *rle, int rle_len, int *dmtf) {
    int out_len = 0;
    int i = 0;
    while (i < rle_len) {
        int tok = rle[i];
        if (tok <= 1) {
            int run = 0;
            int pwr = 1;
            while (i < rle_len && rle[i] <= 1) {
                run += (rle[i] + 1) * pwr;
                pwr <<= 1;
                i++;
            }
            int k;
            for (k = 0; k < run && out_len < BLOCK_LEN; k++) {
                dmtf[out_len++] = 0;
            }
        } else {
            if (out_len < BLOCK_LEN) {
                dmtf[out_len++] = tok - 1;
            }
            i++;
        }
    }
    return out_len;
}

static void mtf_decode(const int *dmtf, int *dbwt) {
    int tbl[NUM_SYMS];
    int i, j;
    for (i = 0; i < NUM_SYMS; i++) tbl[i] = i;
    for (i = 0; i < BLOCK_LEN; i++) {
        int pos = dmtf[i];
        int c = tbl[pos];
        dbwt[i] = c;
        if (pos > 0) {
            for (j = pos; j > 0; j--) tbl[j] = tbl[j - 1];
            tbl[0] = c;
        }
    }
}

static void bwt_decode(const int *dbwt, int primary, int *rec, int *lf) {
    int cnt[NUM_SYMS];
    int first[NUM_SYMS];
    int i;
    for (i = 0; i < NUM_SYMS; i++) cnt[i] = 0;
    for (i = 0; i < BLOCK_LEN; i++) cnt[dbwt[i]]++;
    int sum = 0;
    for (i = 0; i < NUM_SYMS; i++) {
        first[i] = sum;
        sum += cnt[i];
    }
    for (i = 0; i < BLOCK_LEN; i++) {
        int c = dbwt[i];
        lf[i] = first[c];
        first[c]++;
    }
    int idx = primary;
    for (i = BLOCK_LEN - 1; i >= 0; i--) {
        rec[i] = dbwt[idx];
        idx = lf[idx];
    }
}

static int parse_scale(int argc, char **argv) {
    if (argc < 2) return 1;
    int v = 0;
    const char *s = argv[1];
    int i = 0;
    while (s[i] != '\0') {
        if (s[i] < '0' || s[i] > '9') return 1;
        v = v * 10 + (s[i] - '0');
        i++;
    }
    if (v < 1) return 1;
    if (v > 64) return 64;
    return v;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int num_blocks = BASE_BLOCKS * scale;

    BwtScratch *sc = (BwtScratch *)malloc(sizeof(BwtScratch));
    int *raw = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *bwt = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *mtf = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *rle = (int *)malloc((size_t)(BLOCK_LEN * 2) * sizeof(int));
    int *dmtf = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *dbwt = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *rec = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *lf = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));

    uint64_t raw_fnv = 0xcbf29ce484222325ULL;
    uint64_t bwt_fnv = 0xcbf29ce484222325ULL;
    uint64_t rle_fnv = 0xcbf29ce484222325ULL;
    uint64_t dec_fnv = 0xcbf29ce484222325ULL;

    int64_t total_rle_tokens = 0;
    int64_t total_mtf_zeros = 0;
    int64_t total_zero_runs = 0;
    int64_t total_bwt_rounds = 0;
    int max_zrun = 0;
    int blocks_ok = 0;
    int64_t mismatches = 0;

    int b;
    for (b = 0; b < num_blocks; b++) {
        generate_block(raw, b);
        int rounds = 0;
        int primary = bwt_encode(raw, bwt, sc, &rounds);
        int zeros = mtf_encode(bwt, mtf);
        int zruns = 0;
        int bmax = 0;
        int rle_len = rle_encode(mtf, rle, &zruns, &bmax);
        int dec_len = rle_decode(rle, rle_len, dmtf);
        mtf_decode(dmtf, dbwt);
        bwt_decode(dbwt, primary, rec, lf);

        int i;
        int blk_mm = (dec_len == BLOCK_LEN) ? 0 : 1;
        for (i = 0; i < BLOCK_LEN; i++) {
            raw_fnv = fnv_u8(raw_fnv, raw[i]);
            bwt_fnv = fnv_u8(bwt_fnv, bwt[i]);
            dec_fnv = fnv_u8(dec_fnv, rec[i]);
            if (rec[i] != raw[i]) blk_mm++;
        }
        bwt_fnv = fnv_i32(bwt_fnv, primary);
        for (i = 0; i < rle_len; i++) {
            rle_fnv = fnv_i32(rle_fnv, rle[i]);
        }

        total_rle_tokens += rle_len;
        total_mtf_zeros += zeros;
        total_zero_runs += zruns;
        total_bwt_rounds += rounds;
        if (bmax > max_zrun) max_zrun = bmax;
        mismatches += blk_mm;
        if (blk_mm == 0) blocks_ok++;
    }

    int64_t raw_bytes = (int64_t)num_blocks * BLOCK_LEN;
    int64_t milli_ratio = (total_rle_tokens * 1000) / raw_bytes;
    int rt_ok = (blocks_ok == num_blocks && mismatches == 0 && raw_fnv == dec_fnv) ? 1 : 0;

    printf(
        "comp_bwt_mtf_rle scale=%d blocks=%d raw_bytes=%lld rle_tokens=%lld "
        "milli_ratio=%lld mtf_zeros=%lld zero_runs=%lld max_zero_run=%d "
        "bwt_rounds=%lld blocks_ok=%d roundtrip_ok=%d mismatches=%lld "
        "raw_fnv64=%016llx bwt_fnv64=%016llx rle_fnv64=%016llx dec_fnv64=%016llx\n",
        scale,
        num_blocks,
        (long long)raw_bytes,
        (long long)total_rle_tokens,
        (long long)milli_ratio,
        (long long)total_mtf_zeros,
        (long long)total_zero_runs,
        max_zrun,
        (long long)total_bwt_rounds,
        blocks_ok,
        rt_ok,
        (long long)mismatches,
        (unsigned long long)raw_fnv,
        (unsigned long long)bwt_fnv,
        (unsigned long long)rle_fnv,
        (unsigned long long)dec_fnv
    );

    free(sc);
    free(raw);
    free(bwt);
    free(mtf);
    free(rle);
    free(dmtf);
    free(dbwt);
    free(rec);
    free(lf);
    return rt_ok == 1 ? 0 : 1;
}
