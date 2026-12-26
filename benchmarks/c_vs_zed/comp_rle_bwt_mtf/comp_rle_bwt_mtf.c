/*
 * bzip2-Style BWT + MTF + Bijective Base-2 Zero-Run RLE Pipeline (C99).
 *
 * Forward and exact inverse round-trip benchmark over 16 KiB structured text
 * blocks. Deterministic bit-exact counterpart to `comp_rle_bwt_mtf.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BLOCKS = 64,
    BLOCK_SIZE = 16384,
    BLOCK_MASK = 16383,
    ALPHABET = 256,
    RUNA_SYM = 0,
    RUNB_SYM = 1,
    LIT_OFFSET = 1,
    LCG_MASK = 0x7fffffff,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 271828183,
    SEED_STRIDE = 1664525
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Split64;

typedef struct {
    int32_t sa[BLOCK_SIZE];
    int32_t sa2[BLOCK_SIZE];
    int32_t rk[BLOCK_SIZE];
    int32_t rk2[BLOCK_SIZE];
    int32_t cnt[BLOCK_SIZE];
} BwtScratch;

typedef struct {
    int64_t raw_bytes, zrle_syms, zero_runs, max_zrun;
    int64_t runa_syms, runb_syms, bwt_rounds, mismatches, dec_errors;
    Split64 raw_h, zrle_h, rec_h;
} BenchTotals;

static Split64 fnv_init(void) {
    Split64 h = {0xcbf29ce4u, 0x84222325u};
    return h;
}

static Split64 fnv_mix_byte(Split64 h, uint32_t b) {
    uint64_t x = (uint64_t)(h.lo ^ (b & 0xffu));
    uint64_t lo_prod = x * 435u;
    uint64_t hi_acc = (uint64_t)h.hi * 435u + (lo_prod >> 32) + ((x & 0xffffffu) << 8);
    Split64 out = {(uint32_t)(hi_acc & 0xffffffffu), (uint32_t)(lo_prod & 0xffffffffu)};
    return out;
}

static Split64 fnv_mix_i64(Split64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) h = fnv_mix_byte(h, (uint32_t)((u >> (k * 8)) & 0xffu));
    return h;
}

static Split64 fnv_mix_array(Split64 h, const int32_t *arr, int32_t n) {
    for (int32_t i = 0; i < n; i++) {
        h = fnv_mix_byte(h, (uint32_t)(arr[i] & 0xff));
        if (arr[i] >= ALPHABET) h = fnv_mix_byte(h, (uint32_t)((arr[i] >> 8) & 0xff));
    }
    return h;
}

static int32_t lcg_step(int32_t s) {
    return (int32_t)(((int64_t)(s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK);
}

static int32_t put_byte(int32_t *dst, int32_t pos, int32_t ch) {
    if (pos < BLOCK_SIZE) dst[pos++] = ch;
    return pos;
}

static int32_t put_str(int32_t *dst, int32_t pos, const char *s) {
    for (size_t i = 0; s[i] != '\0' && pos < BLOCK_SIZE; i++) dst[pos++] = (unsigned char)s[i];
    return pos;
}

static int32_t put_dec(int32_t *dst, int32_t pos, int32_t val, int32_t digits) {
    if (digits >= 4) pos = put_byte(dst, pos, '0' + ((val / 1000) % 10));
    if (digits >= 3) pos = put_byte(dst, pos, '0' + ((val / 100) % 10));
    if (digits >= 2) pos = put_byte(dst, pos, '0' + ((val / 10) % 10));
    return put_byte(dst, pos, '0' + (val % 10));
}

static int32_t emit_http_log(int32_t *dst, int32_t pos, int32_t rng, int32_t rec) {
    static const char *const methods[4] = {"GET ", "POST ", "PUT ", "HEAD "};
    static const char *const paths[4] = {
        "/api/v2/items/", "/api/v2/blocks/", "/api/v2/index/", "/api/v2/stats/"
    };
    static const char *const codes[4] = {" 200 ", " 201 ", " 204 ", " 304 "};
    pos = put_str(dst, pos, "2026-12-26T08:");
    pos = put_dec(dst, pos, (rng >> 8) % 60, 2);
    pos = put_byte(dst, pos, ':');
    pos = put_dec(dst, pos, (rng >> 14) % 60, 2);
    pos = put_str(dst, pos, "Z ");
    pos = put_str(dst, pos, methods[(rng >> 20) & 3]);
    pos = put_str(dst, pos, paths[(rec + (rng >> 10)) & 3]);
    pos = put_dec(dst, pos, 1000 + ((rng >> 6) % 9000), 4);
    pos = put_str(dst, pos, codes[(rng >> 22) & 3]);
    pos = put_dec(dst, pos, 10 + ((rng >> 12) % 890), 3);
    return put_str(dst, pos, "ms\n");
}

static int32_t emit_csv_row(int32_t *dst, int32_t pos, int32_t rng, int32_t rec) {
    static const char *const zones[4] = {",us-east,temp=", ",us-west,temp=",
                                          ",eu-west,temp=", ",ap-east,temp="};
    static const char *const states[4] = {",OK\n", ",OK\n", ",WARM\n", ",SYNC\n"};
    pos = put_byte(dst, pos, 'T');
    pos = put_dec(dst, pos, 1000 + (rec % 9000), 4);
    pos = put_str(dst, pos, ",rack-");
    pos = put_byte(dst, pos, '0' + (rec & 7));
    pos = put_str(dst, pos, zones[(rng >> 16) & 3]);
    pos = put_dec(dst, pos, 20 + ((rng >> 10) % 45), 2);
    pos = put_byte(dst, pos, '.');
    pos = put_dec(dst, pos, (rng >> 6) % 10, 1);
    pos = put_str(dst, pos, ",load=");
    pos = put_dec(dst, pos, 10 + ((rng >> 13) % 85), 2);
    return put_str(dst, pos, states[(rng >> 21) & 3]);
}

static int32_t emit_ini_stanza(int32_t *dst, int32_t pos, int32_t rng, int32_t rec) {
    static const char *const modes[4] = {"fast\nqueue = ", "balanced\nqueue = ",
                                          "compact\nqueue = ", "verify\nqueue = "};
    pos = put_str(dst, pos, "[worker.svc_");
    pos = put_byte(dst, pos, 'a' + (rec & 7));
    pos = put_str(dst, pos, "]\nmode = ");
    pos = put_str(dst, pos, modes[(rng >> 17) & 3]);
    pos = put_dec(dst, pos, 128 + ((rng >> 9) % 512), 3);
    pos = put_str(dst, pos, "\nretry = ");
    pos = put_dec(dst, pos, 1 + ((rng >> 20) & 7), 1);
    return put_str(dst, pos, "\n\n");
}

static int32_t emit_prose_line(int32_t *dst, int32_t pos, int32_t rng, int32_t rec) {
    static const char *const phrases[8] = {
        "The Burrows-Wheeler transform groups similar contexts together ",
        "so move-to-front coding produces long runs of zero symbols.\n",
        "Bijective base-two run-length coding packs zero runs tightly ",
        "before exact LF-mapping reconstructs every original text byte.\n",
        "Deterministic suffix doubling sorts cyclic rotations cleanly ",
        "without relying on external I/O or mutable global state.\n",
        "Structured logs and telemetry share repeating key prefixes ",
        "that compress sharply under block-sorting pipelines.\n"
    };
    return put_str(dst, pos, phrases[(rec + ((rng >> 15) & 3)) & 7]);
}

static void gen_structured_block(int32_t blk, int32_t *dst) {
    int32_t rng = (SEED_BASE + blk * SEED_STRIDE) & LCG_MASK;
    int32_t kind = blk & 3, pos = 0, rec = 0;
    while (pos < BLOCK_SIZE) {
        rng = lcg_step(rng);
        if (kind == 0) pos = emit_http_log(dst, pos, rng, rec);
        else if (kind == 1) pos = emit_csv_row(dst, pos, rng, rec);
        else if (kind == 2) pos = emit_ini_stanza(dst, pos, rng, rec);
        else pos = emit_prose_line(dst, pos, rng, rec);
        rec++;
    }
}

static int32_t bwt_init_ranks(const int32_t *raw, BwtScratch *sc) {
    int32_t *sa = sc->sa, *rk = sc->rk, *cnt = sc->cnt;
    for (int32_t i = 0; i < ALPHABET; i++) cnt[i] = 0;
    for (int32_t i = 0; i < BLOCK_SIZE; i++) cnt[raw[i]]++;
    for (int32_t i = 1; i < ALPHABET; i++) cnt[i] += cnt[i - 1];
    for (int32_t i = BLOCK_SIZE - 1; i >= 0; i--) sa[--cnt[raw[i]]] = i;
    rk[sa[0]] = 0;
    int32_t classes = 1;
    for (int32_t i = 1; i < BLOCK_SIZE; i++) {
        if (raw[sa[i]] != raw[sa[i - 1]]) classes++;
        rk[sa[i]] = classes - 1;
    }
    return classes;
}

static int32_t bwt_double_step(BwtScratch *sc, int32_t step, int32_t classes) {
    int32_t *sa = sc->sa, *sa2 = sc->sa2, *rk = sc->rk, *rk2 = sc->rk2, *cnt = sc->cnt;
    for (int32_t i = 0; i < BLOCK_SIZE; i++) sa2[i] = (sa[i] - step) & BLOCK_MASK;
    for (int32_t i = 0; i < classes; i++) cnt[i] = 0;
    for (int32_t i = 0; i < BLOCK_SIZE; i++) cnt[rk[sa2[i]]]++;
    for (int32_t i = 1; i < classes; i++) cnt[i] += cnt[i - 1];
    for (int32_t i = BLOCK_SIZE - 1; i >= 0; i--) {
        int32_t idx = sa2[i];
        sa[--cnt[rk[idx]]] = idx;
    }
    rk2[sa[0]] = 0;
    int32_t next_classes = 1;
    for (int32_t i = 1; i < BLOCK_SIZE; i++) {
        int32_t cur = sa[i], prev = sa[i - 1];
        if (rk[cur] != rk[prev] || rk[(cur + step) & BLOCK_MASK] != rk[(prev + step) & BLOCK_MASK]) {
            next_classes++;
        }
        rk2[cur] = next_classes - 1;
    }
    for (int32_t i = 0; i < BLOCK_SIZE; i++) rk[i] = rk2[i];
    return next_classes;
}

static void bwt_forward(
    const int32_t *raw,
    int32_t *bwt,
    BwtScratch *sc,
    int32_t *out_pidx,
    int32_t *out_rounds
) {
    int32_t classes = bwt_init_ranks(raw, sc), rounds = 0;
    for (int32_t step = 1; step < BLOCK_SIZE && classes < BLOCK_SIZE; step <<= 1) {
        rounds++;
        classes = bwt_double_step(sc, step, classes);
    }
    int32_t pidx = 0;
    for (int32_t i = 0; i < BLOCK_SIZE; i++) {
        int32_t s = sc->sa[i];
        if (s == 0) pidx = i;
        bwt[i] = raw[(s - 1) & BLOCK_MASK];
    }
    *out_pidx = pidx;
    *out_rounds = rounds;
}

static void mtf_forward(const int32_t *bwt, int32_t *mtf) {
    int32_t tbl[ALPHABET];
    for (int32_t i = 0; i < ALPHABET; i++) tbl[i] = i;
    for (int32_t i = 0; i < BLOCK_SIZE; i++) {
        int32_t sym = bwt[i], pos = 0;
        while (pos < ALPHABET && tbl[pos] != sym) pos++;
        mtf[i] = pos;
        for (int32_t k = pos; k > 0; k--) tbl[k] = tbl[k - 1];
        tbl[0] = sym;
    }
}

static void zrle_encode(
    const int32_t *mtf,
    int32_t *zrle,
    int32_t *out_len,
    int32_t *out_zruns,
    int32_t *out_max_z,
    int32_t *out_runa,
    int32_t *out_runb
) {
    int32_t w = 0, zruns = 0, max_z = 0, runa = 0, runb = 0, i = 0;
    while (i < BLOCK_SIZE) {
        if (mtf[i] == 0) {
            int32_t run = 0;
            while (i < BLOCK_SIZE && mtf[i] == 0) { run++; i++; }
            zruns++;
            if (run > max_z) max_z = run;
            int32_t rem = run;
            while (rem > 0) {
                int32_t bit = (rem - 1) & 1;
                zrle[w++] = bit;
                if (bit == RUNA_SYM) runa++;
                else runb++;
                rem = (rem - 1) >> 1;
            }
        } else {
            zrle[w++] = mtf[i++] + LIT_OFFSET;
        }
    }
    *out_len = w;
    *out_zruns = zruns;
    *out_max_z = max_z;
    *out_runa = runa;
    *out_runb = runb;
}

static void zrle_decode(
    const int32_t *zrle,
    int32_t zrle_len,
    int32_t *dmtf,
    int32_t *out_len,
    int32_t *out_err
) {
    int32_t pos = 0, err = 0, i = 0;
    while (i < zrle_len) {
        int32_t sym = zrle[i];
        if (sym == RUNA_SYM || sym == RUNB_SYM) {
            int32_t run = 0, pow2 = 1;
            while (i < zrle_len && (zrle[i] == RUNA_SYM || zrle[i] == RUNB_SYM)) {
                run += (zrle[i++] + 1) * pow2;
                pow2 <<= 1;
            }
            for (int32_t k = 0; k < run; k++) {
                if (pos < BLOCK_SIZE) dmtf[pos++] = 0;
                else err = 1;
            }
        } else {
            if (pos < BLOCK_SIZE) dmtf[pos++] = sym - LIT_OFFSET;
            else err = 1;
            i++;
        }
    }
    *out_len = pos;
    *out_err = err;
}

static void mtf_decode(const int32_t *dmtf, int32_t *dbwt) {
    int32_t tbl[ALPHABET];
    for (int32_t i = 0; i < ALPHABET; i++) tbl[i] = i;
    for (int32_t i = 0; i < BLOCK_SIZE; i++) {
        int32_t pos = dmtf[i], sym = tbl[pos];
        dbwt[i] = sym;
        for (int32_t k = pos; k > 0; k--) tbl[k] = tbl[k - 1];
        tbl[0] = sym;
    }
}

static void bwt_inverse(
    const int32_t *dbwt,
    int32_t pidx,
    int32_t *cnt,
    int32_t *lf,
    int32_t *rec
) {
    for (int32_t i = 0; i < ALPHABET; i++) cnt[i] = 0;
    for (int32_t i = 0; i < BLOCK_SIZE; i++) cnt[dbwt[i]]++;
    int32_t sum = 0;
    for (int32_t i = 0; i < ALPHABET; i++) {
        int32_t c = cnt[i];
        cnt[i] = sum;
        sum += c;
    }
    for (int32_t i = 0; i < BLOCK_SIZE; i++) lf[i] = cnt[dbwt[i]]++;
    int32_t idx = pidx;
    for (int32_t k = BLOCK_SIZE - 1; k >= 0; k--) {
        rec[k] = dbwt[idx];
        idx = lf[idx];
    }
}

static int32_t parse_scale(int argc, char **argv) {
    const char *s = NULL;
    if (argc >= 3 && strcmp(argv[1], "--scale") == 0) s = argv[2];
    else if (argc >= 2) s = argv[1];
    if (s == NULL || s[0] == '\0') return 1;
    int64_t val = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return 1;
        val = val * 10 + (int64_t)(s[i] - '0');
    }
    return val > 0 ? (int32_t)val : 1;
}

int main(int argc, char **argv) {
    int32_t scale = parse_scale(argc, argv);
    int32_t total_blocks = BASE_BLOCKS * scale;

    static int32_t raw[BLOCK_SIZE], bwt[BLOCK_SIZE], mtf[BLOCK_SIZE];
    static int32_t zrle[BLOCK_SIZE * 2], dmtf[BLOCK_SIZE], dbwt[BLOCK_SIZE];
    static int32_t rec[BLOCK_SIZE], lf[BLOCK_SIZE];
    static BwtScratch sc;

    BenchTotals tot;
    memset(&tot, 0, sizeof(tot));
    tot.raw_h = fnv_init();
    tot.zrle_h = fnv_init();
    tot.rec_h = fnv_init();

    for (int32_t blk = 0; blk < total_blocks; blk++) {
        int32_t pidx = 0, rounds = 0, zrle_len = 0, zruns = 0, max_z = 0;
        int32_t runa = 0, runb = 0, dec_len = 0, dec_err = 0, mm = 0;

        gen_structured_block(blk, raw);
        bwt_forward(raw, bwt, &sc, &pidx, &rounds);
        mtf_forward(bwt, mtf);
        zrle_encode(mtf, zrle, &zrle_len, &zruns, &max_z, &runa, &runb);
        zrle_decode(zrle, zrle_len, dmtf, &dec_len, &dec_err);
        mtf_decode(dmtf, dbwt);
        bwt_inverse(dbwt, pidx, sc.cnt, lf, rec);

        for (int32_t i = 0; i < BLOCK_SIZE; i++) mm += (raw[i] != rec[i]) ? 1 : 0;
        tot.raw_bytes += BLOCK_SIZE;
        tot.zrle_syms += zrle_len;
        tot.zero_runs += zruns;
        if (max_z > tot.max_zrun) tot.max_zrun = max_z;
        tot.runa_syms += runa;
        tot.runb_syms += runb;
        tot.bwt_rounds += rounds;
        tot.mismatches += mm;
        if (dec_len != BLOCK_SIZE || dec_err != 0) tot.dec_errors++;
        tot.raw_h = fnv_mix_array(tot.raw_h, raw, BLOCK_SIZE);
        tot.zrle_h = fnv_mix_array(fnv_mix_i64(fnv_mix_i64(tot.zrle_h, pidx), zrle_len), zrle, zrle_len);
        tot.rec_h = fnv_mix_array(tot.rec_h, rec, BLOCK_SIZE);
    }

    int64_t milli_ratio = (tot.zrle_syms * 1000) / tot.raw_bytes;
    int ok = (tot.mismatches == 0 && tot.dec_errors == 0 && tot.zrle_syms > 0 &&
              tot.zrle_syms < tot.raw_bytes && tot.zero_runs > 0 &&
              tot.raw_h.hi == tot.rec_h.hi && tot.raw_h.lo == tot.rec_h.lo) ? 1 : 0;

    printf(
        "comp_rle_bwt_mtf scale=%d blocks=%d raw_bytes=%lld zrle_syms=%lld"
        " milli_ratio=%lld zero_runs=%lld max_zrun=%lld runa=%lld runb=%lld"
        " bwt_rounds=%lld mismatches=%lld ok=%d raw_fnv64=%08x%08x"
        " zrle_fnv64=%08x%08x rec_fnv64=%08x%08x\n",
        scale, total_blocks, (long long)tot.raw_bytes, (long long)tot.zrle_syms,
        (long long)milli_ratio, (long long)tot.zero_runs, (long long)tot.max_zrun,
        (long long)tot.runa_syms, (long long)tot.runb_syms, (long long)tot.bwt_rounds,
        (long long)tot.mismatches, ok,
        tot.raw_h.hi, tot.raw_h.lo, tot.zrle_h.hi, tot.zrle_h.lo, tot.rec_h.hi, tot.rec_h.lo
    );
    return ok ? 0 : 1;
}
