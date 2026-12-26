/* Deterministic Zstd-Style Table-Driven FSE / tANS Dual-State Symbol Codec
 * + Serialized Table Header + Lossless Roundtrip Verification Benchmark (C99). */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BLOCKS = 256,
    BLOCK_SIZE = 8192,
    ALPHA = 64,
    TABLE_LOG = 10,
    TABLE_SIZE = 1024,
    TABLE_MASK = 1023,
    TABLE_STEP = 643,
    HDR_BYTES = 80,
    MAX_SCALE = 1000000
};

static const uint32_t M32 = 0xFFFFFFFFU;
static const uint32_t FNV_INIT_HI = 3421674724U;
static const uint32_t FNV_INIT_LO = 2216829733U;
static const uint32_t LCG_MULT = 1664525U;
static const uint32_t LCG_INC = 1013904223U;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int cumul[ALPHA + 1];
    int max_bits[ALPHA];
    int min_st_plus[ALPHA];
    int enc_state[TABLE_SIZE];
} FseEncTable;

typedef struct {
    int dec_sym[TABLE_SIZE];
    int dec_nb[TABLE_SIZE];
    int dec_base[TABLE_SIZE];
} FseDecTable;

typedef struct {
    uint8_t *bytes;
    int len;
    int cap;
    uint64_t acc;
    int cnt;
    int total_bits;
} BitWriter;

typedef struct {
    const uint8_t *bytes;
    int byte_idx;
    uint64_t acc;
    int cnt;
} BitReader;

static uint32_t next_rng(uint32_t s) {
    return (uint32_t)((uint64_t)s * (uint64_t)LCG_MULT + (uint64_t)LCG_INC);
}

static Fnv64 fnv_byte(Fnv64 h, int b) {
    uint64_t x = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t prod = x * 435ULL;
    uint32_t hi = (uint32_t)(((uint64_t)h.hi * 435ULL + (prod >> 32) + ((x & 0xFFFFFFULL) << 8)) & M32);
    uint32_t lo = (uint32_t)(prod & M32);
    Fnv64 out = {hi, lo};
    return out;
}

static int floor_log2_pos(int v) {
    int r = 0;
    int x = v;
    while (x > 1) {
        x >>= 1;
        r++;
    }
    return r;
}

static void bw_init(BitWriter *bw, int init_cap) {
    bw->bytes = (uint8_t *)malloc((size_t)init_cap);
    bw->len = 0;
    bw->cap = init_cap;
    bw->acc = 0;
    bw->cnt = 0;
    bw->total_bits = 0;
}

static void bw_push(BitWriter *bw, uint8_t b) {
    if (bw->len >= bw->cap) {
        bw->cap *= 2;
        bw->bytes = (uint8_t *)realloc(bw->bytes, (size_t)bw->cap);
    }
    bw->bytes[bw->len++] = b;
}

static void bw_write(BitWriter *bw, int val, int nb) {
    bw->acc |= ((uint64_t)(val & ((1 << nb) - 1)) << bw->cnt);
    bw->cnt += nb;
    bw->total_bits += nb;
    while (bw->cnt >= 8) {
        bw_push(bw, (uint8_t)(bw->acc & 255U));
        bw->acc >>= 8;
        bw->cnt -= 8;
    }
}

static void bw_finish(BitWriter *bw) {
    if (bw->cnt > 0) {
        bw_push(bw, (uint8_t)(bw->acc & 255U));
        bw->acc = 0;
        bw->cnt = 0;
    }
}

static void br_init(BitReader *br, const uint8_t *bytes, int total_bits) {
    br->bytes = bytes;
    if (total_bits <= 0) {
        br->byte_idx = -1;
        br->acc = 0;
        br->cnt = 0;
    } else {
        int rem = total_bits & 7;
        if (rem == 0) {
            br->byte_idx = (total_bits >> 3) - 1;
            br->acc = 0;
            br->cnt = 0;
        } else {
            int last = total_bits >> 3;
            br->byte_idx = last - 1;
            br->acc = (uint64_t)(bytes[last] & ((1 << rem) - 1));
            br->cnt = rem;
        }
    }
}

static int br_read(BitReader *br, int nb) {
    while (br->cnt < nb && br->byte_idx >= 0) {
        br->acc = (br->acc << 8) | (uint64_t)br->bytes[br->byte_idx];
        br->cnt += 8;
        br->byte_idx--;
    }
    br->cnt -= nb;
    int val = (int)((br->acc >> br->cnt) & (uint64_t)((1 << nb) - 1));
    br->acc &= ((1ULL << br->cnt) - 1ULL);
    return val;
}

static void gen_block(int blk, int *raw) {
    uint32_t s = (uint32_t)((blk + 1) * 2654435761U) ^ 0x9E3779B9U;
    int regime = blk & 3;
    int prev = 0;
    for (int i = 0; i < BLOCK_SIZE; i++) {
        s = next_rng(s);
        uint32_t r = s >> 16;
        int sym = 0;
        if (regime == 0) {
            if (r < 26000U) {
                sym = (int)(r & 3U);
            } else if (r < 48000U) {
                sym = 4 + (int)((r >> 2) & 7U);
            } else if (r < 60000U) {
                sym = 12 + (int)((r >> 3) & 15U);
            } else {
                sym = (int)(r & 63U);
            }
        } else if (regime == 1) {
            if (r < 34000U) {
                sym = prev;
            } else if (r < 54000U) {
                sym = (prev + 1 + (int)(r & 3U)) & 63;
            } else {
                sym = (int)((r >> 4) & 63U);
            }
        } else if (regime == 2) {
            if ((i & 31) == 0) {
                sym = 60 + (int)(r & 3U);
            } else if (r < 30000U) {
                sym = 2 + (int)(r & 1U);
            } else if (r < 52000U) {
                sym = 32 + (int)((r >> 2) & 7U);
            } else {
                sym = (int)((r >> 5) & 63U);
            }
        } else {
            if (r < 12000U) {
                sym = (int)(r & 15U);
            } else {
                sym = (int)((r >> 3) & 63U);
            }
        }
        raw[i] = sym;
        prev = sym;
    }
}

static void normalize_counts(const int *raw, int *norm) {
    int cnt[ALPHA];
    memset(cnt, 0, sizeof(cnt));
    for (int i = 0; i < BLOCK_SIZE; i++) {
        cnt[raw[i]]++;
    }
    int sum = 0;
    int max_sym = 0;
    int max_cnt = -1;
    for (int s = 0; s < ALPHA; s++) {
        if (cnt[s] > max_cnt) {
            max_cnt = cnt[s];
            max_sym = s;
        }
        if (cnt[s] == 0) {
            norm[s] = 0;
        } else {
            int n = (cnt[s] * TABLE_SIZE + (BLOCK_SIZE / 2)) / BLOCK_SIZE;
            if (n < 1) n = 1;
            norm[s] = n;
            sum += n;
        }
    }
    if (sum < TABLE_SIZE) {
        norm[max_sym] += (TABLE_SIZE - sum);
    } else {
        while (sum > TABLE_SIZE) {
            int best_s = 0;
            int best_n = 0;
            for (int s = 0; s < ALPHA; s++) {
                if (norm[s] > best_n) {
                    best_n = norm[s];
                    best_s = s;
                }
            }
            norm[best_s]--;
            sum--;
        }
    }
}

static void pack_header(const int *norm, uint8_t *hdr) {
    uint64_t acc = 0;
    int cnt = 0;
    int out_i = 0;
    for (int s = 0; s < ALPHA; s++) {
        acc |= ((uint64_t)(norm[s] & 1023) << cnt);
        cnt += 10;
        while (cnt >= 8) {
            hdr[out_i++] = (uint8_t)(acc & 255U);
            acc >>= 8;
            cnt -= 8;
        }
    }
}

static void unpack_header(const uint8_t *hdr, int *norm) {
    uint64_t acc = 0;
    int cnt = 0;
    int in_i = 0;
    for (int s = 0; s < ALPHA; s++) {
        while (cnt < 10) {
            acc |= ((uint64_t)hdr[in_i++] << cnt);
            cnt += 8;
        }
        norm[s] = (int)(acc & 1023U);
        acc >>= 10;
        cnt -= 10;
    }
}

static void spread_symbols(const int *norm, int *table_sym) {
    int pos = 0;
    for (int s = 0; s < ALPHA; s++) {
        int n = norm[s];
        for (int k = 0; k < n; k++) {
            table_sym[pos] = s;
            pos = (pos + TABLE_STEP) & TABLE_MASK;
        }
    }
}

static void build_enc_table(const int *norm, FseEncTable *et) {
    int table_sym[TABLE_SIZE];
    int next_st[ALPHA];
    spread_symbols(norm, table_sym);
    et->cumul[0] = 0;
    for (int s = 0; s < ALPHA; s++) {
        int f = norm[s];
        et->cumul[s + 1] = et->cumul[s] + f;
        next_st[s] = f;
        if (f > 0) {
            int mb = TABLE_LOG - floor_log2_pos(f);
            et->max_bits[s] = mb;
            et->min_st_plus[s] = f << mb;
        } else {
            et->max_bits[s] = 0;
            et->min_st_plus[s] = 0;
        }
    }
    for (int u = 0; u < TABLE_SIZE; u++) {
        int s = table_sym[u];
        int st = next_st[s]++;
        et->enc_state[et->cumul[s] + (st - norm[s])] = u;
    }
}

static void build_dec_table(const int *norm, FseDecTable *dt) {
    int table_sym[TABLE_SIZE];
    int next_st[ALPHA];
    spread_symbols(norm, table_sym);
    for (int s = 0; s < ALPHA; s++) {
        next_st[s] = norm[s];
    }
    for (int u = 0; u < TABLE_SIZE; u++) {
        int s = table_sym[u];
        int st = next_st[s]++;
        int nb = TABLE_LOG - floor_log2_pos(st);
        dt->dec_sym[u] = s;
        dt->dec_nb[u] = nb;
        dt->dec_base[u] = (st << nb) - TABLE_SIZE;
    }
}

static void encode_block(
    const int *raw,
    const int *norm,
    const FseEncTable *et,
    BitWriter *bw,
    int *out_ua,
    int *out_ub
) {
    int state_a = TABLE_SIZE;
    int state_b = TABLE_SIZE;
    for (int i = BLOCK_SIZE - 2; i >= 0; i -= 2) {
        int sb = raw[i + 1];
        int nb_b = (state_b >= et->min_st_plus[sb]) ? et->max_bits[sb] : (et->max_bits[sb] - 1);
        bw_write(bw, state_b, nb_b);
        int sub_b = state_b >> nb_b;
        state_b = TABLE_SIZE + et->enc_state[et->cumul[sb] + (sub_b - norm[sb])];

        int sa = raw[i];
        int nb_a = (state_a >= et->min_st_plus[sa]) ? et->max_bits[sa] : (et->max_bits[sa] - 1);
        bw_write(bw, state_a, nb_a);
        int sub_a = state_a >> nb_a;
        state_a = TABLE_SIZE + et->enc_state[et->cumul[sa] + (sub_a - norm[sa])];
    }
    bw_finish(bw);
    *out_ua = state_a - TABLE_SIZE;
    *out_ub = state_b - TABLE_SIZE;
}

static int decode_block(
    const uint8_t *hdr,
    const uint8_t *payload,
    int total_bits,
    int init_ua,
    int init_ub,
    int *dec
) {
    int norm[ALPHA];
    FseDecTable dt;
    unpack_header(hdr, norm);
    build_dec_table(norm, &dt);
    BitReader br;
    br_init(&br, payload, total_bits);
    int ua = init_ua;
    int ub = init_ub;
    for (int i = 0; i < BLOCK_SIZE; i += 2) {
        dec[i] = dt.dec_sym[ua];
        int ba = br_read(&br, dt.dec_nb[ua]);
        ua = dt.dec_base[ua] + ba;

        dec[i + 1] = dt.dec_sym[ub];
        int bb = br_read(&br, dt.dec_nb[ub]);
        ub = dt.dec_base[ub] + bb;
    }
    return (ua == 0 && ub == 0 && br.cnt == 0 && br.byte_idx == -1) ? 1 : 0;
}

static int parse_scale_str(const char *s) {
    int acc = 0;
    int ok = (s != NULL && s[0] != '\0');
    for (int i = 0; ok && s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && acc <= MAX_SCALE) {
            acc = acc * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= MAX_SCALE) ? acc : 1;
}

static int parse_cli_scale(int argc, char **argv) {
    int scale = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_scale_str(argv[i + 1]);
            i++;
        }
    }
    return scale;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int num_blocks = BASE_BLOCKS * scale;
    int raw[BLOCK_SIZE];
    int dec[BLOCK_SIZE];
    int norm[ALPHA];
    uint8_t hdr[HDR_BYTES];
    FseEncTable et;

    Fnv64 raw_fnv = {FNV_INIT_HI, FNV_INIT_LO};
    Fnv64 comp_fnv = {FNV_INIT_HI, FNV_INIT_LO};
    Fnv64 dec_fnv = {FNV_INIT_HI, FNV_INIT_LO};
    int64_t comp_bytes = 0;
    int64_t comp_bits = 0;
    int blocks_ok = 0;
    int state_ok = 0;
    int64_t mismatches = 0;

    for (int blk = 0; blk < num_blocks; blk++) {
        gen_block(blk, raw);
        for (int i = 0; i < BLOCK_SIZE; i++) {
            raw_fnv = fnv_byte(raw_fnv, raw[i]);
        }
        normalize_counts(raw, norm);
        pack_header(norm, hdr);
        build_enc_table(norm, &et);
        BitWriter bw;
        bw_init(&bw, BLOCK_SIZE);
        int ua = 0;
        int ub = 0;
        encode_block(raw, norm, &et, &bw, &ua, &ub);
        for (int i = 0; i < HDR_BYTES; i++) {
            comp_fnv = fnv_byte(comp_fnv, hdr[i]);
        }
        for (int i = 0; i < bw.len; i++) {
            comp_fnv = fnv_byte(comp_fnv, bw.bytes[i]);
        }
        comp_bytes += HDR_BYTES + bw.len;
        comp_bits += bw.total_bits;

        int sok = decode_block(hdr, bw.bytes, bw.total_bits, ua, ub, dec);
        int bok = 1;
        for (int i = 0; i < BLOCK_SIZE; i++) {
            dec_fnv = fnv_byte(dec_fnv, dec[i]);
            if (dec[i] != raw[i]) {
                mismatches++;
                bok = 0;
            }
        }
        if (bok) blocks_ok++;
        if (sok) state_ok++;
        free(bw.bytes);
    }

    int rt_ok = (blocks_ok == num_blocks && state_ok == num_blocks && mismatches == 0
                 && raw_fnv.hi == dec_fnv.hi && raw_fnv.lo == dec_fnv.lo)
                    ? 1
                    : 0;
    printf(
        "comp_zstd_fse_tans_coder scale=%d blocks=%d raw_syms=%lld comp_bytes=%lld "
        "comp_bits=%lld table_log=%d blocks_ok=%d state_ok=%d roundtrip_ok=%d "
        "mismatches=%lld raw_fnv64=%08x%08x comp_fnv64=%08x%08x dec_fnv64=%08x%08x\n",
        scale,
        num_blocks,
        (long long)num_blocks * (long long)BLOCK_SIZE,
        (long long)comp_bytes,
        (long long)comp_bits,
        TABLE_LOG,
        blocks_ok,
        state_ok,
        rt_ok,
        (long long)mismatches,
        raw_fnv.hi,
        raw_fnv.lo,
        comp_fnv.hi,
        comp_fnv.lo,
        dec_fnv.hi,
        dec_fnv.lo
    );
    return rt_ok == 1 ? 0 : 1;
}
