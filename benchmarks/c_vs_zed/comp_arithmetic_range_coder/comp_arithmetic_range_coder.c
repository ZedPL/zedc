/*
 * Adaptive Order-0 / Order-1 Carryless 32-bit Range Coder Benchmark (C99).
 *
 * Generates a deterministic skewed byte corpus across 4 entropy regimes (Zipf/geometric skew,
 * Markov bigram-correlated telemetry text, run-heavy sensor delta streams, and bursty regime-shift
 * binary data), encodes and decodes every block with BOTH an adaptive order-0 Fenwick-tree model
 * and an adaptive 32-context order-1 Fenwick-tree model using a carryless 32-bit range coder, and
 * verifies exact bit-for-bit round-trip equality with 64-bit FNV-1a checksums.
 *
 * Bit-exact parity with Pure Zed (`comp_arithmetic_range_coder.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BLOCK_SIZE 16384
#define BLOCKS_PER_SCALE 8
#define NSYM 256
#define BIT_STRIDE 257
#define N_CTX 32
#define MAX_TOTAL 16384
#define STEP0 8
#define STEP1 12
#define RC_TOP 16777216U
#define RC_BOT 65536U

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t freq[NSYM];
    int64_t bit[BIT_STRIDE];
    int64_t total;
    int64_t rescales;
} Model0;

typedef struct {
    int64_t freq[N_CTX * NSYM];
    int64_t bit[N_CTX * BIT_STRIDE];
    int64_t total[N_CTX];
    int64_t rescales;
} Model1;

typedef struct {
    uint8_t *data;
    int64_t len;
    int64_t cap;
} ByteBuf;

typedef struct {
    int64_t raw_bytes;
    int64_t comp0_bytes;
    int64_t comp1_bytes;
    int64_t rescales0;
    int64_t rescales1;
    int64_t rt0_ok;
    int64_t rt1_ok;
    Hash64 raw_fnv;
    Hash64 comp0_fnv;
    Hash64 comp1_fnv;
} BenchAcc;

static uint32_t next_rng(uint32_t s) {
    return (uint32_t)((uint64_t)s * 1664525ULL + 1013904223ULL);
}

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_byte(Hash64 h, uint8_t b) {
    uint64_t x = (uint64_t)(h.lo ^ (uint32_t)b);
    uint64_t p = x * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)(((uint64_t)h.hi * 435ULL + (p >> 32) + ((x & 0xFFFFFFULL) << 8)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(p & 0xFFFFFFFFULL);
    return out;
}

static Hash64 fnv_u32(Hash64 h, uint32_t v) {
    h = fnv_byte(h, (uint8_t)(v & 0xFFU));
    h = fnv_byte(h, (uint8_t)((v >> 8) & 0xFFU));
    h = fnv_byte(h, (uint8_t)((v >> 16) & 0xFFU));
    h = fnv_byte(h, (uint8_t)((v >> 24) & 0xFFU));
    return h;
}

static Hash64 fnv_slice(Hash64 h, const uint8_t *buf, int64_t n) {
    for (int64_t i = 0; i < n; ++i) {
        h = fnv_byte(h, buf[i]);
    }
    return h;
}

static void buf_init(ByteBuf *b, int64_t cap) {
    b->data = (uint8_t *)malloc((size_t)cap);
    if (!b->data) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }
    b->len = 0;
    b->cap = cap;
}

static void buf_push(ByteBuf *b, uint8_t v) {
    if (b->len >= b->cap) {
        int64_t ncap = b->cap * 2;
        uint8_t *nd = (uint8_t *)realloc(b->data, (size_t)ncap);
        if (!nd) {
            fprintf(stderr, "reallocation failed\n");
            exit(1);
        }
        b->data = nd;
        b->cap = ncap;
    }
    b->data[b->len++] = v;
}

static void buf_free(ByteBuf *b) {
    free(b->data);
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
}

static int64_t ctx_of_byte(uint8_t b) {
    if (b == 0) {
        return 0;
    }
    if (b <= 7) {
        return (int64_t)b;
    }
    if (b == 10 || b == 13) {
        return 8;
    }
    if (b == 32) {
        return 9;
    }
    if (b >= 48 && b <= 57) {
        return 10;
    }
    if (b == 'a') {
        return 11;
    }
    if (b == 'e') {
        return 12;
    }
    if (b == 'i') {
        return 13;
    }
    if (b == 'o') {
        return 14;
    }
    if (b == 'u') {
        return 15;
    }
    if (b == 't') {
        return 16;
    }
    if (b == 'n') {
        return 17;
    }
    if (b == 's') {
        return 18;
    }
    if (b == 'r') {
        return 19;
    }
    if (b >= 'a' && b <= 'z') {
        return 20;
    }
    if (b >= 'A' && b <= 'Z') {
        return 21;
    }
    if (b == '{' || b == '}' || b == '"' || b == ':' || b == ',' || b == '=' || b == ';') {
        return 22;
    }
    if (b < 128) {
        return 23;
    }
    return 24 + (int64_t)((b >> 4) & 7);
}

static void push_str_bounded(uint8_t *dst, int64_t *pos, const char *s) {
    for (size_t i = 0; s[i] != '\0' && *pos < BLOCK_SIZE; ++i) {
        dst[(*pos)++] = (uint8_t)s[i];
    }
}

static void push_d2_bounded(uint8_t *dst, int64_t *pos, int64_t v) {
    int64_t x = v % 100;
    if (*pos < BLOCK_SIZE) {
        dst[(*pos)++] = (uint8_t)('0' + (x / 10));
    }
    if (*pos < BLOCK_SIZE) {
        dst[(*pos)++] = (uint8_t)('0' + (x % 10));
    }
}

/* Regime 0: Zipf/geometric heavily skewed byte stream with rare escapes */
static void gen_regime0(uint8_t *dst, int64_t blk, uint32_t seed) {
    uint32_t rng = seed;
    for (int64_t i = 0; i < BLOCK_SIZE; ++i) {
        rng = next_rng(rng);
        uint32_t u = (rng >> 16) & 0xFFFFU;
        uint8_t sym;
        if (u < 24576U) {
            sym = 0;
        } else if (u < 39321U) {
            sym = 1;
        } else if (u < 49152U) {
            sym = 2;
        } else if (u < 55705U) {
            sym = 3;
        } else if (u < 59900U) {
            sym = (uint8_t)(4 + ((rng >> 8) & 3U));
        } else if (u < 63200U) {
            sym = (uint8_t)(8 + ((rng >> 8) & 15U));
        } else {
            sym = (uint8_t)(((rng >> 8) + (uint32_t)(blk * 17)) & 255U);
        }
        dst[i] = sym;
    }
}

/* Regime 1: Structured JSON-like telemetry with strong order-1 bigram transitions */
static void gen_regime1(uint8_t *dst, int64_t blk, uint32_t seed) {
    static const char *const k_hosts[4] = {
        "us-west-01",
        "us-east-02",
        "eu-cent-03",
        "ap-sout-04",
    };
    static const char *const k_ops[4] = {
        "encode_range",
        "decode_range",
        "rescale_tree",
        "verify_crc64",
    };
    uint32_t rng = seed;
    int64_t pos = 0;
    int64_t rec = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        push_str_bounded(dst, &pos, "{\"host\":\"");
        push_str_bounded(dst, &pos, k_hosts[(rng >> 20) & 3U]);
        push_str_bounded(dst, &pos, "\",\"op\":\"");
        push_str_bounded(dst, &pos, k_ops[(rng >> 18) & 3U]);
        push_str_bounded(dst, &pos, "\",\"seq\":");
        push_d2_bounded(dst, &pos, (blk * 7 + rec) % 97);
        push_str_bounded(dst, &pos, ",\"lat\":");
        push_d2_bounded(dst, &pos, (int64_t)((rng >> 12) & 63U) + 10);
        if ((rng & 7U) != 0U) {
            push_str_bounded(dst, &pos, ",\"ok\":true}\n");
        } else {
            push_str_bounded(dst, &pos, ",\"ok\":false}\n");
        }
        rec++;
    }
}

/* Regime 2: Run-heavy Markov sensor delta stream */
static void gen_regime2(uint8_t *dst, int64_t blk, uint32_t seed) {
    uint32_t rng = seed;
    int64_t cur = (blk * 29 + 64) & 255;
    for (int64_t i = 0; i < BLOCK_SIZE; ++i) {
        rng = next_rng(rng);
        uint32_t u = (rng >> 16) & 255U;
        if (u < 140U) {
            /* hold steady */
        } else if (u < 190U) {
            cur = (cur + 1) & 255;
        } else if (u < 236U) {
            cur = (cur + 255) & 255;
        } else if (u < 250U) {
            int64_t step = (int64_t)((rng >> 8) & 7U) - 3;
            cur = (cur + step + 256) & 255;
        } else {
            cur = (int64_t)((rng >> 8) & 255U);
        }
        dst[i] = (uint8_t)cur;
    }
}

/* Regime 3: Piece-wise non-stationary binary chunks (stress-tests adaptive rescaling) */
static void gen_regime3(uint8_t *dst, int64_t blk, uint32_t seed) {
    uint32_t rng = seed;
    for (int64_t i = 0; i < BLOCK_SIZE; ++i) {
        rng = next_rng(rng);
        int64_t phase = (i / 1024 + blk) & 3;
        uint32_t u = (rng >> 16) & 255U;
        uint8_t sym;
        if (phase == 0) {
            sym = (u < 200U) ? (uint8_t)(128 + (u & 7U)) : (uint8_t)((rng >> 8) & 255U);
        } else if (phase == 1) {
            sym = (u < 210U) ? (uint8_t)(48 + (u % 10U)) : (uint8_t)(32 + (u & 15U));
        } else if (phase == 2) {
            sym = (u < 180U) ? (uint8_t)(240 + (u & 3U)) : (uint8_t)(192 + ((rng >> 8) & 31U));
        } else {
            sym = (u < 160U) ? (uint8_t)(97 + (u & 7U)) : (uint8_t)((rng >> 8) & 255U);
        }
        dst[i] = sym;
    }
}

static void generate_block(uint8_t *dst, int64_t blk) {
    uint32_t seed = (uint32_t)((uint64_t)0x9E3779B9ULL + (uint64_t)blk * 2654435761ULL);
    int64_t mode = blk % 4;
    if (mode == 0) {
        gen_regime0(dst, blk, seed);
    } else if (mode == 1) {
        gen_regime1(dst, blk, seed);
    } else if (mode == 2) {
        gen_regime2(dst, blk, seed);
    } else {
        gen_regime3(dst, blk, seed);
    }
}

/* Fenwick tree helpers */
static void bit_add(int64_t *bit, int64_t base, int64_t idx, int64_t delta) {
    int64_t i = idx;
    while (i <= NSYM) {
        bit[base + i] += delta;
        i += i & -i;
    }
}

static int64_t bit_sum(const int64_t *bit, int64_t base, int64_t cnt) {
    int64_t s = 0;
    int64_t i = cnt;
    while (i > 0) {
        s += bit[base + i];
        i -= i & -i;
    }
    return s;
}

static void fenwick_find(
    const int64_t *bit, int64_t base, int64_t target, int64_t *out_sym, int64_t *out_cum
) {
    int64_t idx = 0;
    int64_t cum = 0;
    for (int64_t step = 128; step > 0; step >>= 1) {
        int64_t nxt = idx + step;
        if (nxt <= NSYM && cum + bit[base + nxt] <= target) {
            idx = nxt;
            cum += bit[base + nxt];
        }
    }
    *out_sym = idx;
    *out_cum = cum;
}

/* Order-0 adaptive model */
static void model0_init(Model0 *m) {
    memset(m->bit, 0, sizeof(m->bit));
    for (int64_t i = 0; i < NSYM; ++i) {
        m->freq[i] = 1;
        bit_add(m->bit, 0, i + 1, 1);
    }
    m->total = NSYM;
    m->rescales = 0;
}

static void model0_rescale(Model0 *m) {
    memset(m->bit, 0, sizeof(m->bit));
    int64_t tot = 0;
    for (int64_t i = 0; i < NSYM; ++i) {
        int64_t nf = (m->freq[i] + 1) >> 1;
        m->freq[i] = nf;
        bit_add(m->bit, 0, i + 1, nf);
        tot += nf;
    }
    m->total = tot;
    m->rescales++;
}

static void model0_update(Model0 *m, int64_t sym) {
    m->freq[sym] += STEP0;
    bit_add(m->bit, 0, sym + 1, STEP0);
    m->total += STEP0;
    if (m->total >= MAX_TOTAL) {
        model0_rescale(m);
    }
}

/* Order-1 adaptive 32-context model */
static void model1_init(Model1 *m) {
    memset(m->bit, 0, sizeof(m->bit));
    for (int64_t c = 0; c < N_CTX; ++c) {
        int64_t fbase = c * NSYM;
        int64_t bbase = c * BIT_STRIDE;
        for (int64_t i = 0; i < NSYM; ++i) {
            m->freq[fbase + i] = 1;
            bit_add(m->bit, bbase, i + 1, 1);
        }
        m->total[c] = NSYM;
    }
    m->rescales = 0;
}

static void model1_rescale_ctx(Model1 *m, int64_t c) {
    int64_t fbase = c * NSYM;
    int64_t bbase = c * BIT_STRIDE;
    for (int64_t i = 0; i <= NSYM; ++i) {
        m->bit[bbase + i] = 0;
    }
    int64_t tot = 0;
    for (int64_t i = 0; i < NSYM; ++i) {
        int64_t nf = (m->freq[fbase + i] + 1) >> 1;
        m->freq[fbase + i] = nf;
        bit_add(m->bit, bbase, i + 1, nf);
        tot += nf;
    }
    m->total[c] = tot;
    m->rescales++;
}

static void model1_update(Model1 *m, int64_t c, int64_t sym) {
    int64_t fbase = c * NSYM;
    int64_t bbase = c * BIT_STRIDE;
    m->freq[fbase + sym] += STEP1;
    bit_add(m->bit, bbase, sym + 1, STEP1);
    m->total[c] += STEP1;
    if (m->total[c] >= MAX_TOTAL) {
        model1_rescale_ctx(m, c);
    }
}

/* Carryless 32-bit range coder normalization */
static void rc_enc_norm(uint32_t *low_p, uint32_t *range_p, ByteBuf *out) {
    uint32_t low = *low_p;
    uint32_t range = *range_p;
    while (((low ^ (low + range)) < RC_TOP) || (range < RC_BOT)) {
        if ((low ^ (low + range)) >= RC_TOP) {
            range = (uint32_t)(0U - low) & (RC_BOT - 1U);
        }
        buf_push(out, (uint8_t)((low >> 24) & 0xFFU));
        low <<= 8;
        range <<= 8;
    }
    *low_p = low;
    *range_p = range;
}

static void rc_dec_norm(
    const uint8_t *comp,
    int64_t comp_len,
    uint32_t *low_p,
    uint32_t *range_p,
    uint32_t *code_p,
    int64_t *pos_p
) {
    uint32_t low = *low_p;
    uint32_t range = *range_p;
    uint32_t code = *code_p;
    int64_t pos = *pos_p;
    while (((low ^ (low + range)) < RC_TOP) || (range < RC_BOT)) {
        if ((low ^ (low + range)) >= RC_TOP) {
            range = (uint32_t)(0U - low) & (RC_BOT - 1U);
        }
        uint8_t b = (pos < comp_len) ? comp[pos++] : 0U;
        code = (code << 8) | (uint32_t)b;
        low <<= 8;
        range <<= 8;
    }
    *low_p = low;
    *range_p = range;
    *code_p = code;
    *pos_p = pos;
}

static int64_t range_encode_order0(const uint8_t *raw, int64_t n, ByteBuf *out) {
    Model0 m;
    model0_init(&m);
    uint32_t low = 0U;
    uint32_t range = 0xFFFFFFFFU;
    for (int64_t i = 0; i < n; ++i) {
        int64_t sym = (int64_t)raw[i];
        int64_t cum = bit_sum(m.bit, 0, sym);
        uint32_t rv = range / (uint32_t)m.total;
        low += (uint32_t)cum * rv;
        range = (uint32_t)m.freq[sym] * rv;
        rc_enc_norm(&low, &range, out);
        model0_update(&m, sym);
    }
    buf_push(out, (uint8_t)((low >> 24) & 0xFFU));
    buf_push(out, (uint8_t)((low >> 16) & 0xFFU));
    buf_push(out, (uint8_t)((low >> 8) & 0xFFU));
    buf_push(out, (uint8_t)(low & 0xFFU));
    return m.rescales;
}

static void range_decode_order0(const uint8_t *comp, int64_t comp_len, uint8_t *dec, int64_t n) {
    Model0 m;
    model0_init(&m);
    uint32_t low = 0U;
    uint32_t range = 0xFFFFFFFFU;
    uint32_t code = 0U;
    int64_t pos = 0;
    for (int64_t i = 0; i < 4; ++i) {
        uint8_t b = (pos < comp_len) ? comp[pos++] : 0U;
        code = (code << 8) | (uint32_t)b;
    }
    for (int64_t i = 0; i < n; ++i) {
        uint32_t rv = range / (uint32_t)m.total;
        int64_t t0 = (int64_t)((uint32_t)(code - low) / rv);
        int64_t target = (t0 >= m.total) ? (m.total - 1) : t0;
        int64_t sym = 0;
        int64_t cum = 0;
        fenwick_find(m.bit, 0, target, &sym, &cum);
        low += (uint32_t)cum * rv;
        range = (uint32_t)m.freq[sym] * rv;
        rc_dec_norm(comp, comp_len, &low, &range, &code, &pos);
        dec[i] = (uint8_t)sym;
        model0_update(&m, sym);
    }
}

static int64_t range_encode_order1(const uint8_t *raw, int64_t n, ByteBuf *out, Model1 *m) {
    model1_init(m);
    uint32_t low = 0U;
    uint32_t range = 0xFFFFFFFFU;
    uint8_t prev = 0U;
    for (int64_t i = 0; i < n; ++i) {
        int64_t c = ctx_of_byte(prev);
        int64_t sym = (int64_t)raw[i];
        int64_t cum = bit_sum(m->bit, c * BIT_STRIDE, sym);
        uint32_t rv = range / (uint32_t)m->total[c];
        low += (uint32_t)cum * rv;
        range = (uint32_t)m->freq[c * NSYM + sym] * rv;
        rc_enc_norm(&low, &range, out);
        model1_update(m, c, sym);
        prev = raw[i];
    }
    buf_push(out, (uint8_t)((low >> 24) & 0xFFU));
    buf_push(out, (uint8_t)((low >> 16) & 0xFFU));
    buf_push(out, (uint8_t)((low >> 8) & 0xFFU));
    buf_push(out, (uint8_t)(low & 0xFFU));
    return m->rescales;
}

static void range_decode_order1(const uint8_t *comp, int64_t comp_len, uint8_t *dec, int64_t n, Model1 *m) {
    model1_init(m);
    uint32_t low = 0U;
    uint32_t range = 0xFFFFFFFFU;
    uint32_t code = 0U;
    int64_t pos = 0;
    for (int64_t i = 0; i < 4; ++i) {
        uint8_t b = (pos < comp_len) ? comp[pos++] : 0U;
        code = (code << 8) | (uint32_t)b;
    }
    uint8_t prev = 0U;
    for (int64_t i = 0; i < n; ++i) {
        int64_t c = ctx_of_byte(prev);
        uint32_t rv = range / (uint32_t)m->total[c];
        int64_t t0 = (int64_t)((uint32_t)(code - low) / rv);
        int64_t target = (t0 >= m->total[c]) ? (m->total[c] - 1) : t0;
        int64_t sym = 0;
        int64_t cum = 0;
        fenwick_find(m->bit, c * BIT_STRIDE, target, &sym, &cum);
        low += (uint32_t)cum * rv;
        range = (uint32_t)m->freq[c * NSYM + sym] * rv;
        rc_dec_norm(comp, comp_len, &low, &range, &code, &pos);
        dec[i] = (uint8_t)sym;
        model1_update(m, c, sym);
        prev = (uint8_t)sym;
    }
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(c - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t scale = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            scale = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (scale < 1) {
        scale = 1;
    }
    if (scale > 8) {
        scale = 8;
    }
    return scale;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t total_blocks = scale * BLOCKS_PER_SCALE;

    uint8_t *raw = (uint8_t *)malloc(BLOCK_SIZE);
    uint8_t *dec0 = (uint8_t *)malloc(BLOCK_SIZE);
    uint8_t *dec1 = (uint8_t *)malloc(BLOCK_SIZE);
    Model1 *m1 = (Model1 *)malloc(sizeof(Model1));
    if (!raw || !dec0 || !dec1 || !m1) {
        fprintf(stderr, "allocation failed\n");
        free(raw);
        free(dec0);
        free(dec1);
        free(m1);
        return 1;
    }

    BenchAcc acc;
    memset(&acc, 0, sizeof(acc));
    acc.raw_fnv = fnv_init();
    acc.comp0_fnv = fnv_init();
    acc.comp1_fnv = fnv_init();

    for (int64_t blk = 0; blk < total_blocks; ++blk) {
        generate_block(raw, blk);

        ByteBuf c0;
        buf_init(&c0, BLOCK_SIZE + 64);
        int64_t r0 = range_encode_order0(raw, BLOCK_SIZE, &c0);
        range_decode_order0(c0.data, c0.len, dec0, BLOCK_SIZE);

        ByteBuf c1;
        buf_init(&c1, BLOCK_SIZE + 64);
        int64_t r1 = range_encode_order1(raw, BLOCK_SIZE, &c1, m1);
        range_decode_order1(c1.data, c1.len, dec1, BLOCK_SIZE, m1);

        int ok0 = (memcmp(raw, dec0, BLOCK_SIZE) == 0);
        int ok1 = (memcmp(raw, dec1, BLOCK_SIZE) == 0);

        acc.raw_bytes += BLOCK_SIZE;
        acc.comp0_bytes += c0.len;
        acc.comp1_bytes += c1.len;
        acc.rescales0 += r0;
        acc.rescales1 += r1;
        acc.rt0_ok += ok0 ? 1 : 0;
        acc.rt1_ok += ok1 ? 1 : 0;
        acc.raw_fnv = fnv_slice(acc.raw_fnv, dec1, BLOCK_SIZE);
        acc.comp0_fnv = fnv_slice(fnv_u32(acc.comp0_fnv, (uint32_t)c0.len), c0.data, c0.len);
        acc.comp1_fnv = fnv_slice(fnv_u32(acc.comp1_fnv, (uint32_t)c1.len), c1.data, c1.len);

        buf_free(&c0);
        buf_free(&c1);
    }

    int64_t rt_match = (acc.rt0_ok == total_blocks && acc.rt1_ok == total_blocks) ? 1 : 0;
    printf(
        "comp_arithmetic_range_coder scale=%" PRId64 " blocks=%" PRId64 " raw_bytes=%" PRId64
        " comp0_bytes=%" PRId64 " comp1_bytes=%" PRId64 " rescales0=%" PRId64
        " rescales1=%" PRId64 " rt0_ok=%" PRId64 " rt1_ok=%" PRId64 " rt_match=%" PRId64
        " raw_fnv64=%08x%08x comp0_fnv64=%08x%08x comp1_fnv64=%08x%08x\n",
        scale,
        total_blocks,
        acc.raw_bytes,
        acc.comp0_bytes,
        acc.comp1_bytes,
        acc.rescales0,
        acc.rescales1,
        acc.rt0_ok,
        acc.rt1_ok,
        rt_match,
        acc.raw_fnv.hi,
        acc.raw_fnv.lo,
        acc.comp0_fnv.hi,
        acc.comp0_fnv.lo,
        acc.comp1_fnv.hi,
        acc.comp1_fnv.lo
    );

    free(m1);
    free(dec1);
    free(dec0);
    free(raw);
    return rt_match == 1 ? 0 : 1;
}
