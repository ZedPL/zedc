#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BLOCKS = 4,
    PAYLOAD_SIZE = 65536,
    RECORD_SIZE = 64,
    ALPHA = 256,
    TABLE_LOG = 11,
    TABLE_SIZE = 2048,
    TABLE_MASK = 2047,
    TABLE_STEP = 1283,
    HDR_BYTES = 384,
    MAX_COMP_BYTES = 65600,
    MAX_SCALE = 1000000
};

static const uint32_t FNV_INIT_HI = 3421674724u;
static const uint32_t FNV_INIT_LO = 2216829733u;
static const uint32_t LCG_MULT = 1664525u;
static const uint32_t LCG_INC = 1013904223u;
static const uint32_t SEED_MULT = 2654435761u;
static const uint32_t SEED_XOR = 2654435769u;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int cumul[ALPHA];
    int max_bits[ALPHA];
    int thresh[ALPHA];
    int enc_state[TABLE_SIZE];
} FseEncTable;

typedef struct {
    int dec_sym[TABLE_SIZE];
    int dec_nb[TABLE_SIZE];
    int dec_base[TABLE_SIZE];
} FseDecTable;

typedef struct {
    uint8_t bytes[MAX_COMP_BYTES];
    int len;
    int64_t acc;
    int cnt;
    int64_t total_bits;
} BitWriter;

typedef struct {
    const uint8_t *bytes;
    int idx;
    int64_t acc;
    int cnt;
} BitReader;

static inline uint32_t next_rng(uint32_t s) {
    return s * LCG_MULT + LCG_INC;
}

static inline Fnv64 fnv_byte(Fnv64 h, int b) {
    uint64_t x = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t prod = x * 435ULL;
    uint32_t hi = (uint32_t)(((uint64_t)h.hi * 435ULL + (prod >> 32) + ((x & 16777215ULL) << 8)) & 0xFFFFFFFFULL);
    Fnv64 out;
    out.hi = hi;
    out.lo = (uint32_t)(prod & 0xFFFFFFFFULL);
    return out;
}

static inline int floor_log2_pos(int v) {
    int r = 0;
    while (v > 1) {
        v >>= 1;
        r++;
    }
    return r;
}

static void gen_payload(int blk, uint8_t *raw) {
    uint32_t rng = (uint32_t)(blk + 1) * SEED_MULT ^ SEED_XOR;
    int num_records = PAYLOAD_SIZE / RECORD_SIZE;
    for (int r = 0; r < num_records; r++) {
        int base = r * RECORD_SIZE;
        rng = next_rng(rng);
        int kind = (int)((rng >> 16) & 7u);
        int flags = (int)((rng >> 20) & 15u);
        raw[base + 0] = 90u;
        raw[base + 1] = 83u;
        raw[base + 2] = (uint8_t)kind;
        raw[base + 3] = (uint8_t)flags;

        for (int j = 4; j < 20; j++) {
            rng = next_rng(rng);
            int u = (int)((rng >> 16) & 63u);
            int b;
            if (u < 20) {
                b = 97 + (u & 7);
            } else if (u < 44) {
                b = 97 + ((u - 20) % 26);
            } else if (u < 56) {
                b = 48 + ((u - 44) % 10);
            } else {
                b = 95;
            }
            raw[base + j] = (uint8_t)b;
        }

        for (int j = 20; j < 36; j++) {
            rng = next_rng(rng);
            int a = (int)((rng >> 16) & 15u);
            int c = (int)((rng >> 20) & 15u);
            int b = 128 + a - c;
            raw[base + j] = (uint8_t)(b & 255);
        }

        for (int j = 36; j < 56; j++) {
            rng = next_rng(rng);
            int sel = (int)((rng >> 16) & 31u);
            int b;
            if (sel < 16) {
                b = 0;
            } else if (sel < 24) {
                b = 32;
            } else if (sel < 28) {
                b = 255;
            } else {
                b = (kind * 16 + (j & 15)) & 255;
            }
            raw[base + j] = (uint8_t)b;
        }

        for (int j = 56; j < 64; j++) {
            rng = next_rng(rng);
            raw[base + j] = (uint8_t)((rng >> 16) & 255u);
        }
    }
}

static void normalize_counts(const uint8_t *raw, int *norm) {
    int hist[ALPHA];
    for (int s = 0; s < ALPHA; s++) {
        hist[s] = 0;
        norm[s] = 0;
    }
    for (int i = 0; i < PAYLOAD_SIZE; i++) {
        hist[raw[i]]++;
    }

    int sum = 0;
    for (int s = 0; s < ALPHA; s++) {
        if (hist[s] > 0) {
            int scaled = (int)(((int64_t)hist[s] * (int64_t)TABLE_SIZE) / (int64_t)PAYLOAD_SIZE);
            if (scaled < 1) {
                scaled = 1;
            }
            norm[s] = scaled;
            sum += scaled;
        }
    }

    while (sum < TABLE_SIZE) {
        int best_s = 0;
        int64_t best_err = -1;
        for (int s = 0; s < ALPHA; s++) {
            if (hist[s] > 0) {
                int64_t err = (int64_t)hist[s] * (int64_t)TABLE_SIZE - (int64_t)norm[s] * (int64_t)PAYLOAD_SIZE;
                if (best_err < 0 || err > best_err) {
                    best_err = err;
                    best_s = s;
                }
            }
        }
        norm[best_s]++;
        sum++;
    }

    while (sum > TABLE_SIZE) {
        int best_s = 0;
        int64_t best_excess = -1;
        for (int s = 0; s < ALPHA; s++) {
            if (norm[s] > 1) {
                int64_t excess = (int64_t)norm[s] * (int64_t)PAYLOAD_SIZE - (int64_t)hist[s] * (int64_t)TABLE_SIZE;
                if (best_excess < 0 || excess > best_excess) {
                    best_excess = excess;
                    best_s = s;
                }
            }
        }
        norm[best_s]--;
        sum--;
    }
}

static void pack_header(const int *norm, uint8_t *hdr) {
    for (int k = 0; k < ALPHA / 2; k++) {
        int a = norm[2 * k];
        int b = norm[2 * k + 1];
        hdr[3 * k + 0] = (uint8_t)(a & 255);
        hdr[3 * k + 1] = (uint8_t)(((a >> 8) & 15) | ((b & 15) << 4));
        hdr[3 * k + 2] = (uint8_t)((b >> 4) & 255);
    }
}

static void unpack_header(const uint8_t *hdr, int *norm) {
    for (int k = 0; k < ALPHA / 2; k++) {
        int b0 = (int)hdr[3 * k + 0];
        int b1 = (int)hdr[3 * k + 1];
        int b2 = (int)hdr[3 * k + 2];
        norm[2 * k] = b0 | ((b1 & 15) << 8);
        norm[2 * k + 1] = (b1 >> 4) | (b2 << 4);
    }
}

static void spread_symbols(const int *norm, int *sym_spread) {
    for (int u = 0; u < TABLE_SIZE; u++) {
        sym_spread[u] = 0;
    }
    int pos = 0;
    for (int s = 0; s < ALPHA; s++) {
        int c = norm[s];
        for (int j = 0; j < c; j++) {
            sym_spread[pos] = s;
            pos = (pos + TABLE_STEP) & TABLE_MASK;
        }
    }
}

static void build_enc_table(const int *norm, FseEncTable *et) {
    int sym_spread[TABLE_SIZE];
    int next_idx[ALPHA];
    spread_symbols(norm, sym_spread);

    int total = 0;
    for (int s = 0; s < ALPHA; s++) {
        et->cumul[s] = total;
        next_idx[s] = total;
        int c = norm[s];
        if (c > 0) {
            int mb = TABLE_LOG - floor_log2_pos(c);
            et->max_bits[s] = mb;
            et->thresh[s] = c << mb;
        } else {
            et->max_bits[s] = 0;
            et->thresh[s] = 0;
        }
        total += c;
    }

    for (int u = 0; u < TABLE_SIZE; u++) {
        int s = sym_spread[u];
        int idx = next_idx[s];
        et->enc_state[idx] = u;
        next_idx[s] = idx + 1;
    }
}

static void build_dec_table(const int *norm, FseDecTable *dt) {
    int sym_spread[TABLE_SIZE];
    int next_occ[ALPHA];
    spread_symbols(norm, sym_spread);

    for (int s = 0; s < ALPHA; s++) {
        next_occ[s] = norm[s];
    }

    for (int u = 0; u < TABLE_SIZE; u++) {
        int s = sym_spread[u];
        int occ = next_occ[s];
        next_occ[s] = occ + 1;
        int nb = TABLE_LOG - floor_log2_pos(occ);
        dt->dec_sym[u] = s;
        dt->dec_nb[u] = nb;
        dt->dec_base[u] = (occ << nb) - TABLE_SIZE;
    }
}

static inline void bw_write_bits(BitWriter *bw, int val, int nb) {
    bw->acc |= ((int64_t)val << bw->cnt);
    bw->cnt += nb;
    bw->total_bits += nb;
    while (bw->cnt >= 8) {
        bw->bytes[bw->len] = (uint8_t)(bw->acc & 255);
        bw->len++;
        bw->acc >>= 8;
        bw->cnt -= 8;
    }
}

static void encode_block(const uint8_t *raw, const int *norm, const FseEncTable *et, BitWriter *bw) {
    bw->len = 0;
    bw->acc = 0;
    bw->cnt = 0;
    bw->total_bits = 0;

    int st = TABLE_SIZE;
    for (int i = PAYLOAD_SIZE - 1; i >= 0; i--) {
        int s = (int)raw[i];
        int mb = et->max_bits[s];
        int nb = st < et->thresh[s] ? mb - 1 : mb;
        int low = st & ((1 << nb) - 1);
        bw_write_bits(bw, low, nb);
        int occ = st >> nb;
        int u = et->enc_state[et->cumul[s] + occ - norm[s]];
        st = TABLE_SIZE + u;
    }

    bw_write_bits(bw, st - TABLE_SIZE, TABLE_LOG);
    bw_write_bits(bw, 1, 1);
    if (bw->cnt > 0) {
        bw->bytes[bw->len] = (uint8_t)(bw->acc & 255);
        bw->len++;
        bw->acc = 0;
        bw->cnt = 0;
    }
}

static inline int br_read_bits(BitReader *br, int nb) {
    while (br->cnt < nb && br->idx >= 0) {
        br->acc = (br->acc << 8) | (int64_t)br->bytes[br->idx];
        br->cnt += 8;
        br->idx--;
    }
    int shift = br->cnt - nb;
    int val = (int)((br->acc >> shift) & (((int64_t)1 << nb) - 1));
    br->cnt = shift;
    br->acc &= (((int64_t)1 << shift) - 1);
    return val;
}

static int decode_block(const uint8_t *hdr, const uint8_t *comp, int comp_len, uint8_t *dec) {
    int norm[ALPHA];
    FseDecTable dt;
    unpack_header(hdr, norm);
    build_dec_table(norm, &dt);

    if (comp_len <= 0) {
        return 0;
    }
    int last_b = (int)comp[comp_len - 1];
    if (last_b <= 0) {
        return 0;
    }
    int top = floor_log2_pos(last_b);
    BitReader br;
    br.bytes = comp;
    br.idx = comp_len - 2;
    br.acc = (int64_t)(last_b & ((1 << top) - 1));
    br.cnt = top;

    int u = br_read_bits(&br, TABLE_LOG);
    for (int i = 0; i < PAYLOAD_SIZE; i++) {
        int s = dt.dec_sym[u];
        int nb = dt.dec_nb[u];
        int base = dt.dec_base[u];
        dec[i] = (uint8_t)s;
        int low = br_read_bits(&br, nb);
        u = base + low;
    }
    return (u == 0 && br.idx == -1 && br.cnt == 0) ? 1 : 0;
}

static int parse_scale_str(const char *s) {
    if (!s || s[0] == '\0') {
        return 1;
    }
    int64_t v = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return 1;
        }
        v = v * 10 + (int64_t)(s[i] - '0');
        if (v > MAX_SCALE) {
            return MAX_SCALE;
        }
    }
    return v < 1 ? 1 : (int)v;
}

static int parse_cli_scale(int argc, char **argv) {
    int sc = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            sc = parse_scale_str(argv[i + 1]);
            i++;
        }
    }
    return sc;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int num_blocks = BASE_BLOCKS * scale;

    uint8_t *raw = (uint8_t *)malloc((size_t)PAYLOAD_SIZE);
    uint8_t *dec = (uint8_t *)malloc((size_t)PAYLOAD_SIZE);
    BitWriter *bw = (BitWriter *)malloc(sizeof(BitWriter));
    if (!raw || !dec || !bw) {
        free(raw);
        free(dec);
        free(bw);
        return 2;
    }

    Fnv64 raw_fnv = {FNV_INIT_HI, FNV_INIT_LO};
    Fnv64 comp_fnv = {FNV_INIT_HI, FNV_INIT_LO};
    Fnv64 dec_fnv = {FNV_INIT_HI, FNV_INIT_LO};
    int64_t comp_bytes = 0;
    int64_t comp_bits = 0;
    int blocks_ok = 0;
    int state_ok = 0;
    int64_t mismatches = 0;

    int norm[ALPHA];
    uint8_t hdr[HDR_BYTES];
    FseEncTable et;

    for (int blk = 0; blk < num_blocks; blk++) {
        gen_payload(blk, raw);
        for (int i = 0; i < PAYLOAD_SIZE; i++) {
            raw_fnv = fnv_byte(raw_fnv, (int)raw[i]);
        }
        normalize_counts(raw, norm);
        pack_header(norm, hdr);
        build_enc_table(norm, &et);
        encode_block(raw, norm, &et, bw);

        for (int i = 0; i < HDR_BYTES; i++) {
            comp_fnv = fnv_byte(comp_fnv, (int)hdr[i]);
        }
        for (int i = 0; i < bw->len; i++) {
            comp_fnv = fnv_byte(comp_fnv, (int)bw->bytes[i]);
        }
        comp_bytes += (int64_t)(HDR_BYTES + bw->len);
        comp_bits += bw->total_bits;

        int sok = decode_block(hdr, bw->bytes, bw->len, dec);
        int bok = 1;
        for (int i = 0; i < PAYLOAD_SIZE; i++) {
            dec_fnv = fnv_byte(dec_fnv, (int)dec[i]);
            if (dec[i] != raw[i]) {
                mismatches++;
                bok = 0;
            }
        }
        if (bok) {
            blocks_ok++;
        }
        if (sok) {
            state_ok++;
        }
    }

    int rt_ok = (blocks_ok == num_blocks && state_ok == num_blocks && mismatches == 0
                 && raw_fnv.hi == dec_fnv.hi && raw_fnv.lo == dec_fnv.lo)
                    ? 1
                    : 0;

    printf(
        "comp_zstd_fse_compress scale=%d blocks=%d payload_bytes=%lld comp_bytes=%lld "
        "comp_bits=%lld table_log=%d blocks_ok=%d state_ok=%d roundtrip_ok=%d "
        "mismatches=%lld raw_fnv64=%08x%08x comp_fnv64=%08x%08x dec_fnv64=%08x%08x\n",
        scale,
        num_blocks,
        (long long)num_blocks * (long long)PAYLOAD_SIZE,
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

    free(raw);
    free(dec);
    free(bw);
    return rt_ok == 1 ? 0 : 1;
}
