/*
 * Burrows-Wheeler Transform (16 KiB Suffix-Sorted Blocks) + Move-To-Front +
 * Bijective Zero-Run RLE + Exact Inverse Decode Round-Trip Benchmark (C99).
 *
 * Bit-exact C99 counterpart to `comp_rle_mtf_bwt_block.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BLOCKS = 32,
    BLOCK_LEN = 16384,
    BLOCK_MASK = 16383,
    NUM_SYMS = 256,
    RLE_CAP = 32768,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 314159265,
    SEED_STRIDE = 1664525
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t raw_bytes;
    int64_t rle_syms;
    int64_t zero_runs;
    int64_t max_zrun;
    int64_t bwt_rounds;
    int64_t mismatches;
    int64_t dec_errors;
    U64 h;
} BenchAcc;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        h.hi = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.lo = prod & M32;
    }
    return h;
}

static int64_t write_byte(int64_t *dst, int64_t pos, int64_t b) {
    if (pos < BLOCK_LEN) {
        dst[pos++] = b;
    }
    return pos;
}

static int64_t write_str(int64_t *dst, int64_t pos, const char *s) {
    for (size_t i = 0; s[i] != '\0' && pos < BLOCK_LEN; ++i) {
        dst[pos++] = (int64_t)(unsigned char)s[i];
    }
    return pos;
}

static int64_t write_digits3(int64_t *dst, int64_t pos, int64_t v) {
    pos = write_byte(dst, pos, 48 + (v / 100) % 10);
    pos = write_byte(dst, pos, 48 + (v / 10) % 10);
    return write_byte(dst, pos, 48 + v % 10);
}

static int64_t write_digits2(int64_t *dst, int64_t pos, int64_t v) {
    pos = write_byte(dst, pos, 48 + (v / 10) % 10);
    return write_byte(dst, pos, 48 + v % 10);
}

static const char *lvl_tok(int64_t k) {
    static const char *const T[4] = {"INFO", "WARN", "DBUG", "PERF"};
    return T[k & 3];
}

static const char *op_tok(int64_t k) {
    static const char *const T[4] = {"READ", "SYNC", "SCAN", "PACK"};
    return T[k & 3];
}

static const char *code_line(int64_t k) {
    static const char *const T[8] = {
        "local step(x: int) -> int {\n",
        "    if x < limit { acc = acc + x; }\n",
        "    else { acc = acc + 1; }\n",
        "    while i < blk_len;\n",
        "    sa_next = bitAnd(sa_cur + step, 16383);\n",
        "    mtf_out = mtf_encode(bwt_buf);\n",
        "    rle_len = rle_encode(mtf_out);\n",
        "    return acc;\n}\n"
    };
    return T[k & 7];
}

static void gen_block(int64_t blk, int64_t *raw) {
    int64_t reg = blk & 3;
    int64_t rng = lcg_next((SEED_BASE + blk * SEED_STRIDE) & M31);
    int64_t pos = 0;
    int64_t rec = 0;
    while (pos < BLOCK_LEN) {
        rng = lcg_next(rng);
        if (reg == 0) {
            pos = write_str(raw, pos, "{\"id\":");
            pos = write_digits3(raw, pos, 100 + ((rng >> 10) % 900));
            pos = write_str(raw, pos, ",\"svc\":\"node-");
            pos = write_byte(raw, pos, 48 + (rec & 7));
            pos = write_str(raw, pos, "\",\"lvl\":\"");
            pos = write_str(raw, pos, lvl_tok((rng >> 18) & 3));
            pos = write_str(raw, pos, "\",\"ms\":");
            pos = write_digits2(raw, pos, 10 + ((rng >> 12) % 89));
            pos = write_str(raw, pos, ",\"tag\":\"");
            int64_t tlen = 6 + ((rng >> 20) & 7);
            for (int64_t k = 0; k < tlen; ++k) {
                pos = write_byte(raw, pos, 97 + ((rec + k * 3 + ((rng >> 8) & 3)) % 12));
            }
            pos = write_str(raw, pos, "\"}\n");
        } else if (reg == 1) {
            pos = write_str(raw, pos, "2026-12-");
            pos = write_digits2(raw, pos, 10 + (rec & 15));
            pos = write_str(raw, pos, ",shard-");
            pos = write_byte(raw, pos, 48 + ((rng >> 12) & 7));
            pos = write_str(raw, pos, ",op=");
            pos = write_str(raw, pos, op_tok((rng >> 16) & 3));
            pos = write_str(raw, pos, ",bytes=");
            pos = write_digits3(raw, pos, 100 + ((rng >> 9) % 900));
            pos = write_byte(raw, pos, 48 + (rec % 10));
            pos = write_str(raw, pos, ",status=OK\n");
        } else if (reg == 2) {
            int64_t ln = (rng >> 14) & 7;
            pos = write_str(raw, pos, code_line(ln));
            if ((rec & 3) == 0) {
                pos = write_str(raw, pos, code_line((ln + 1) & 7));
            }
        } else {
            pos = write_str(raw, pos, "<entry k=\"");
            pos = write_byte(raw, pos, 97 + ((rec + ((rng >> 10) & 7)) % 16));
            pos = write_byte(raw, pos, 97 + ((rec * 3 + ((rng >> 14) & 7)) % 16));
            pos = write_str(raw, pos, "\">The block transform groups repeated context symbols cleanly (");
            pos = write_digits3(raw, pos, (blk * 37 + rec) % 1000);
            pos = write_str(raw, pos, ").</entry>\n");
        }
        rec += 1;
    }
}

static void bwt_encode(
    const int64_t *raw,
    int64_t *bwt,
    int64_t *sa,
    int64_t *sa2,
    int64_t *rk,
    int64_t *rk2,
    int64_t *cnt,
    int64_t *out_pidx,
    int64_t *out_rounds
) {
    memset(cnt, 0, (size_t)NUM_SYMS * sizeof(int64_t));
    for (int64_t i = 0; i < BLOCK_LEN; ++i) cnt[raw[i]] += 1;
    for (int64_t c = 1; c < NUM_SYMS; ++c) cnt[c] += cnt[c - 1];
    for (int64_t i = BLOCK_LEN - 1; i >= 0; --i) {
        int64_t b = raw[i];
        sa[--cnt[b]] = i;
    }
    rk[sa[0]] = 0;
    int64_t classes = 1;
    for (int64_t i = 1; i < BLOCK_LEN; ++i) {
        if (raw[sa[i]] != raw[sa[i - 1]]) classes += 1;
        rk[sa[i]] = classes - 1;
    }
    int64_t step = 1;
    int64_t rounds = 0;
    while (step < BLOCK_LEN && classes < BLOCK_LEN) {
        for (int64_t i = 0; i < BLOCK_LEN; ++i) {
            sa2[i] = (sa[i] - step + BLOCK_LEN) & BLOCK_MASK;
        }
        memset(cnt, 0, (size_t)classes * sizeof(int64_t));
        for (int64_t i = 0; i < BLOCK_LEN; ++i) cnt[rk[sa2[i]]] += 1;
        for (int64_t c = 1; c < classes; ++c) cnt[c] += cnt[c - 1];
        for (int64_t i = BLOCK_LEN - 1; i >= 0; --i) {
            int64_t idx = sa2[i];
            sa[--cnt[rk[idx]]] = idx;
        }
        rk2[sa[0]] = 0;
        int64_t nclasses = 1;
        for (int64_t i = 1; i < BLOCK_LEN; ++i) {
            int64_t cur = sa[i];
            int64_t prev = sa[i - 1];
            int64_t same = (rk[cur] == rk[prev]) &&
                (rk[(cur + step) & BLOCK_MASK] == rk[(prev + step) & BLOCK_MASK]);
            if (!same) nclasses += 1;
            rk2[cur] = nclasses - 1;
        }
        int64_t *tmp = rk;
        rk = rk2;
        rk2 = tmp;
        classes = nclasses;
        step <<= 1;
        rounds += 1;
    }
    int64_t pidx = 0;
    for (int64_t i = 0; i < BLOCK_LEN; ++i) {
        int64_t s = sa[i];
        bwt[i] = raw[(s + BLOCK_MASK) & BLOCK_MASK];
        if (s == 0) pidx = i;
    }
    *out_pidx = pidx;
    *out_rounds = rounds;
}

static void mtf_encode(const int64_t *bwt, int64_t *mtf) {
    int64_t tbl[NUM_SYMS];
    for (int64_t i = 0; i < NUM_SYMS; ++i) tbl[i] = i;
    for (int64_t i = 0; i < BLOCK_LEN; ++i) {
        int64_t b = bwt[i];
        int64_t pos = 0;
        while (pos < NUM_SYMS && tbl[pos] != b) pos += 1;
        mtf[i] = pos;
        for (int64_t k = pos; k > 0; --k) tbl[k] = tbl[k - 1];
        tbl[0] = b;
    }
}

static int64_t flush_zero_run(int64_t *rle, int64_t out_len, int64_t zrun) {
    while (zrun > 0) {
        int64_t z = zrun - 1;
        rle[out_len++] = z & 1;
        zrun = z >> 1;
    }
    return out_len;
}

static int64_t rle_encode(
    const int64_t *mtf,
    int64_t *rle,
    int64_t *out_zruns,
    int64_t *out_max_zrun
) {
    int64_t out_len = 0;
    int64_t zrun = 0;
    int64_t zruns = 0;
    int64_t max_z = 0;
    for (int64_t i = 0; i < BLOCK_LEN; ++i) {
        int64_t v = mtf[i];
        if (v == 0) {
            zrun += 1;
        } else {
            if (zrun > 0) {
                zruns += 1;
                if (zrun > max_z) max_z = zrun;
                out_len = flush_zero_run(rle, out_len, zrun);
                zrun = 0;
            }
            rle[out_len++] = v + 1;
        }
    }
    if (zrun > 0) {
        zruns += 1;
        if (zrun > max_z) max_z = zrun;
        out_len = flush_zero_run(rle, out_len, zrun);
    }
    *out_zruns = zruns;
    *out_max_zrun = max_z;
    return out_len;
}

static int64_t rle_decode(
    const int64_t *rle,
    int64_t rle_len,
    int64_t *dec_mtf,
    int64_t *out_overflow
) {
    int64_t out_len = 0;
    int64_t run = 0;
    int64_t weight = 1;
    int64_t overflow = 0;
    for (int64_t i = 0; i < rle_len; ++i) {
        int64_t sym = rle[i];
        if (sym <= 1) {
            run += (sym + 1) * weight;
            weight <<= 1;
        } else {
            while (run-- > 0) {
                if (out_len < BLOCK_LEN) dec_mtf[out_len++] = 0;
                else overflow += 1;
            }
            run = 0;
            weight = 1;
            if (out_len < BLOCK_LEN) dec_mtf[out_len++] = sym - 1;
            else overflow += 1;
        }
    }
    while (run-- > 0) {
        if (out_len < BLOCK_LEN) dec_mtf[out_len++] = 0;
        else overflow += 1;
    }
    *out_overflow = overflow;
    return out_len;
}

static void mtf_decode(const int64_t *dec_mtf, int64_t *dec_bwt) {
    int64_t tbl[NUM_SYMS];
    for (int64_t i = 0; i < NUM_SYMS; ++i) tbl[i] = i;
    for (int64_t i = 0; i < BLOCK_LEN; ++i) {
        int64_t pos = dec_mtf[i];
        int64_t b = tbl[pos];
        dec_bwt[i] = b;
        for (int64_t k = pos; k > 0; --k) tbl[k] = tbl[k - 1];
        tbl[0] = b;
    }
}

static void bwt_decode(
    const int64_t *dec_bwt,
    int64_t pidx,
    int64_t *cnt,
    int64_t *lf,
    int64_t *rec
) {
    memset(cnt, 0, (size_t)NUM_SYMS * sizeof(int64_t));
    for (int64_t i = 0; i < BLOCK_LEN; ++i) cnt[dec_bwt[i]] += 1;
    int64_t sum = 0;
    for (int64_t c = 0; c < NUM_SYMS; ++c) {
        int64_t t = cnt[c];
        cnt[c] = sum;
        sum += t;
    }
    for (int64_t i = 0; i < BLOCK_LEN; ++i) {
        int64_t b = dec_bwt[i];
        lf[i] = cnt[b]++;
    }
    int64_t cur = pidx;
    for (int64_t k = BLOCK_LEN - 1; k >= 0; --k) {
        rec[k] = dec_bwt[cur];
        cur = lf[cur];
    }
}

static int64_t mix_arr(const int64_t *a, int64_t n) {
    int64_t acc = 1469598103;
    for (int64_t i = 0; i < n; ++i) acc = ((acc ^ a[i]) * 16777619) & M31;
    return acc;
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc < 2) return 1;
    int64_t v = 0;
    for (const char *s = argv[1]; *s != '\0'; ++s) {
        if (*s < '0' || *s > '9') return 1;
        v = v * 10 + (int64_t)(*s - '0');
    }
    return v > 0 ? v : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_blocks = BASE_BLOCKS * scale;
    int64_t *pool = (int64_t *)calloc((size_t)(12 * BLOCK_LEN + RLE_CAP), sizeof(int64_t));
    if (!pool) return 1;
    int64_t *raw = pool + 0 * BLOCK_LEN;
    int64_t *bwt = pool + 1 * BLOCK_LEN;
    int64_t *mtf = pool + 2 * BLOCK_LEN;
    int64_t *dec_mtf = pool + 3 * BLOCK_LEN;
    int64_t *dec_bwt = pool + 4 * BLOCK_LEN;
    int64_t *rec = pool + 5 * BLOCK_LEN;
    int64_t *sa = pool + 6 * BLOCK_LEN;
    int64_t *sa2 = pool + 7 * BLOCK_LEN;
    int64_t *rk = pool + 8 * BLOCK_LEN;
    int64_t *rk2 = pool + 9 * BLOCK_LEN;
    int64_t *cnt = pool + 10 * BLOCK_LEN;
    int64_t *lf = pool + 11 * BLOCK_LEN;
    int64_t *rle = pool + 12 * BLOCK_LEN;
    BenchAcc acc;
    memset(&acc, 0, sizeof(acc));
    acc.h.hi = FNV_INIT_HI;
    acc.h.lo = FNV_INIT_LO;
    for (int64_t blk = 0; blk < total_blocks; ++blk) {
        gen_block(blk, raw);
        int64_t pidx = 0, rounds = 0, zruns = 0, max_z = 0, overflow = 0;
        bwt_encode(raw, bwt, sa, sa2, rk, rk2, cnt, &pidx, &rounds);
        mtf_encode(bwt, mtf);
        int64_t rle_len = rle_encode(mtf, rle, &zruns, &max_z);
        int64_t dec_len = rle_decode(rle, rle_len, dec_mtf, &overflow);
        mtf_decode(dec_mtf, dec_bwt);
        bwt_decode(dec_bwt, pidx, cnt, lf, rec);
        int64_t mm = 0;
        for (int64_t i = 0; i < BLOCK_LEN; ++i) mm += (rec[i] != raw[i]);
        int64_t rle_mix = mix_arr(rle, rle_len);
        int64_t rec_mix = mix_arr(rec, BLOCK_LEN);
        acc.h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(acc.h, pidx), rle_len), rle_mix), rec_mix);
        acc.raw_bytes += BLOCK_LEN;
        acc.rle_syms += rle_len;
        acc.zero_runs += zruns;
        if (max_z > acc.max_zrun) acc.max_zrun = max_z;
        acc.bwt_rounds += rounds;
        acc.mismatches += mm;
        if (dec_len != BLOCK_LEN || overflow != 0) acc.dec_errors += 1;
    }
    int64_t milli_ratio = (acc.rle_syms * 1000) / acc.raw_bytes;
    int64_t ok = (acc.mismatches == 0 && acc.dec_errors == 0 && acc.rle_syms > 0 &&
                  acc.rle_syms < acc.raw_bytes && acc.zero_runs > 0) ? 1 : 0;
    U64 h1 = fnv_i64(fnv_i64(fnv_i64(fnv_i64(acc.h, total_blocks), acc.raw_bytes),
                             acc.rle_syms), acc.zero_runs);
    U64 hf = fnv_i64(fnv_i64(fnv_i64(h1, acc.max_zrun), acc.bwt_rounds), acc.mismatches);
    printf("comp_rle_mtf_bwt_block scale=%" PRId64 " blocks=%" PRId64 " raw_bytes=%" PRId64
           " rle_syms=%" PRId64 " milli_ratio=%" PRId64 " zero_runs=%" PRId64
           " max_zrun=%" PRId64 " bwt_rounds=%" PRId64 " mismatches=%" PRId64
           " ok=%" PRId64 " checksum=%08" PRIx64 "%08" PRIx64 "\n",
           scale, total_blocks, acc.raw_bytes, acc.rle_syms, milli_ratio, acc.zero_runs,
           acc.max_zrun, acc.bwt_rounds, acc.mismatches, ok, hf.hi, hf.lo);
    free(pool);
    return ok ? 0 : 1;
}
