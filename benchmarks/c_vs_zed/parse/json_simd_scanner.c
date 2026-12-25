/*
 * Branch-minimized SWAR JSON structural scanner + recursive DOM-free value aggregator.
 * Scans and aggregates 262,144 bytes of deterministic nested JSON (objects, arrays, floats,
 * escaped strings, booleans, nulls) across multiple passes with bit-exact key/num/string FNV-1a
 * checksums and zero DOM allocation.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define DOC_BYTES 262144
#define BLOCK_BYTES 32
#define PASSES 64
#define MAX_TAPE 131072
#define NUM_PATCHES 16
#define MAX_DEPTH_LIMIT 64

#define EVEN_BITS 0x55555555U
#define ODD_BITS 0xAAAAAAAAU
#define U32_MASK 0xFFFFFFFFU
#define DEBRUIJN_MUL 0x077CB531U

#define FNV_INIT_HI 3421674724U
#define FNV_INIT_LO 2216829733U
#define FNV_PRIME_LO 435U

#define LCG_MUL 1103515245U
#define LCG_INC 12345U
#define LCG_MASK 0x7FFFFFFFU

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int pos;
    int ok;
    int64_t objs;
    int64_t arrs;
    int64_t keys;
    int64_t strs;
    int64_t nums;
    int64_t bools;
    int64_t nulls;
    int64_t max_depth;
    int64_t str_bytes;
    double num_sum;
    Hash64 key_hash;
    Hash64 num_hash;
    Hash64 str_hash;
} AggState;

typedef struct {
    int len;
    int patches[NUM_PATCHES];
    int patch_cnt;
} GenInfo;

static const uint8_t DEBRUIJN_LUT[32] = {
    0,  1,  28, 2,  29, 14, 24, 3,  30, 22, 20, 15, 25, 17, 4,  8,
    31, 27, 13, 23, 21, 19, 16, 7,  26, 12, 18, 6,  11, 5,  10, 9
};

static const double POW10_TBL[10] = {
    1.0, 10.0, 100.0, 1000.0, 10000.0, 100000.0, 1000000.0, 10000000.0, 100000000.0, 1000000000.0
};

static inline Hash64 fnv_init(void) {
    Hash64 h = { FNV_INIT_HI, FNV_INIT_LO };
    return h;
}

static inline Hash64 fnv_byte(Hash64 h, uint32_t b) {
    uint32_t lo_x = h.lo ^ (b & 255U);
    uint64_t lo_prod = (uint64_t)lo_x * (uint64_t)FNV_PRIME_LO;
    uint32_t carry = (uint32_t)(lo_prod >> 32);
    uint32_t hi_shl = (lo_x & 0xFFFFFFU) << 8;
    uint32_t hi_new = (uint32_t)((uint64_t)h.hi * (uint64_t)FNV_PRIME_LO + carry + hi_shl);
    Hash64 out = { hi_new, (uint32_t)(lo_prod & U32_MASK) };
    return out;
}

static inline Hash64 fnv_u32(Hash64 h, uint32_t v) {
    h = fnv_byte(h, v);
    h = fnv_byte(h, v >> 8);
    h = fnv_byte(h, v >> 16);
    return fnv_byte(h, v >> 24);
}

static inline Hash64 fnv_i64(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(u & U32_MASK));
    return fnv_u32(h, (uint32_t)(u >> 32));
}

static inline uint32_t lcg_next(uint32_t s) {
    return (s * LCG_MUL + LCG_INC) & LCG_MASK;
}

static int buf_push_str(uint8_t *buf, int pos, const char *s) {
    while (*s != '\0') {
        buf[pos++] = (uint8_t)(*s++);
    }
    return pos;
}

static int buf_push_int(uint8_t *buf, int pos, int64_t v) {
    char tmp[32];
    int n = 0;
    uint64_t mag = 0;
    if (v < 0) {
        buf[pos++] = (uint8_t)'-';
        mag = (uint64_t)(-v);
    } else {
        mag = (uint64_t)v;
    }
    if (mag == 0) {
        buf[pos++] = (uint8_t)'0';
        return pos;
    }
    while (mag > 0) {
        tmp[n++] = (char)('0' + (int)(mag % 10U));
        mag /= 10U;
    }
    while (n > 0) {
        buf[pos++] = (uint8_t)tmp[--n];
    }
    return pos;
}

static int buf_push_float(uint8_t *buf, int pos, int neg, int whole, int frac, int exp10) {
    if (neg != 0) {
        buf[pos++] = (uint8_t)'-';
    }
    pos = buf_push_int(buf, pos, whole);
    buf[pos++] = (uint8_t)'.';
    buf[pos++] = (uint8_t)('0' + ((frac / 100) % 10));
    buf[pos++] = (uint8_t)('0' + ((frac / 10) % 10));
    buf[pos++] = (uint8_t)('0' + (frac % 10));
    if (exp10 != 0) {
        buf[pos++] = (uint8_t)'e';
        if (exp10 > 0) {
            buf[pos++] = (uint8_t)'+';
            buf[pos++] = (uint8_t)('0' + exp10);
        } else {
            buf[pos++] = (uint8_t)'-';
            buf[pos++] = (uint8_t)('0' + (-exp10));
        }
    }
    return pos;
}

static GenInfo generate_json_doc(uint8_t *buf) {
    static const char *const KINDS[4] = { "trace", "metric", "event", "audit" };
    static const char *const ZONES[4] = { "us-w1", "eu-c1", "ap-n1", "us-e2" };
    GenInfo info;
    memset(&info, 0, sizeof(info));
    int pos = 0;
    pos = buf_push_str(
        buf, pos,
        "{\"schema\":\"zed.simdjson.v1\",\"meta\":{\"ver\":1,\"shards\":8,"
        "\"active\":true,\"note\":null},\"records\":["
    );
    uint32_t seed = 2463534242U & LCG_MASK;
    int rec = 0;
    while (DOC_BYTES - pos > 380) {
        if (rec > 0) {
            buf[pos++] = (uint8_t)',';
            if ((rec & 3) == 0) {
                buf[pos++] = (uint8_t)'\n';
                buf[pos++] = (uint8_t)' ';
            }
        }
        uint32_t s1 = lcg_next(seed);
        uint32_t s2 = lcg_next(s1);
        uint32_t s3 = lcg_next(s2);
        uint32_t s4 = lcg_next(s3);
        uint32_t s5 = lcg_next(s4);
        seed = s5;
        int kind_idx = (int)((s1 >> 8) & 3U);
        int zone_idx = (int)((s2 >> 8) & 3U);
        int ok_flag = (int)((s3 >> 8) & 1U);
        int score_neg = (int)((s4 >> 8) & 1U);
        int score_w = 10 + (int)((s4 >> 10) % 90U);
        int score_f = (int)((s5 >> 8) % 1000U);
        int score_e = (int)((s5 >> 18) % 3U) - 1;

        pos = buf_push_str(buf, pos, "{\"id\":");
        if (info.patch_cnt < NUM_PATCHES && (rec % 17) == 0) {
            info.patches[info.patch_cnt++] = pos;
            buf[pos++] = (uint8_t)('1' + (rec % 9));
        }
        pos = buf_push_int(buf, pos, rec + 100);
        pos = buf_push_str(buf, pos, ",\"kind\":\"");
        pos = buf_push_str(buf, pos, KINDS[kind_idx]);
        pos = buf_push_str(buf, pos, "\",\"ok\":");
        pos = buf_push_str(buf, pos, ok_flag != 0 ? "true" : "false");
        pos = buf_push_str(buf, pos, ",\"msg\":\"op\\t\\\"v");
        pos = buf_push_int(buf, pos, rec & 31);
        pos = buf_push_str(buf, pos, "\\\"\\\\\\u0041\\n");
        pos = buf_push_str(buf, pos, ZONES[zone_idx]);
        pos = buf_push_str(buf, pos, "\",\"score\":");
        pos = buf_push_float(buf, pos, score_neg, score_w, score_f, score_e);
        pos = buf_push_str(buf, pos, ",\"geo\":{\"lat\":");
        pos = buf_push_float(buf, pos, (rec & 1), 12 + (rec % 60), (int)((s1 >> 12) % 1000U), 0);
        pos = buf_push_str(buf, pos, ",\"lon\":");
        pos = buf_push_float(buf, pos, ((rec >> 1) & 1), 5 + (rec % 120), (int)((s2 >> 12) % 1000U), 0);
        pos = buf_push_str(buf, pos, ",\"tags\":[\"k\\\"");
        pos = buf_push_int(buf, pos, rec & 7);
        pos = buf_push_str(buf, pos, "\",\"p\\\\");
        pos = buf_push_str(buf, pos, ZONES[zone_idx]);
        pos = buf_push_str(buf, pos, "\"]},\"vals\":[");
        pos = buf_push_int(buf, pos, (int)((s3 >> 10) % 2000U) - 500);
        buf[pos++] = (uint8_t)',';
        pos = buf_push_float(buf, pos, 0, (int)((s1 >> 16) % 50U), (int)((s2 >> 16) % 1000U), -1);
        buf[pos++] = (uint8_t)',';
        pos = buf_push_str(buf, pos, (rec % 3 == 0) ? "null" : "true");
        pos = buf_push_str(buf, pos, "]}");
        rec++;
    }
    pos = buf_push_str(buf, pos, "],\"pad\":\"");
    while (pos < DOC_BYTES - 2) {
        buf[pos] = (uint8_t)('a' + (pos % 26));
        pos++;
    }
    buf[pos++] = (uint8_t)'"';
    buf[pos++] = (uint8_t)'}';
    info.len = pos;
    return info;
}

static void init_class_lut(uint8_t lut[256]) {
    memset(lut, 0, 256);
    lut[(uint8_t)'"'] = 1;
    lut[(uint8_t)'\\'] = 2;
    lut[(uint8_t)'{'] = 4;
    lut[(uint8_t)'}'] = 4;
    lut[(uint8_t)'['] = 4;
    lut[(uint8_t)']'] = 4;
    lut[(uint8_t)':'] = 4;
    lut[(uint8_t)','] = 4;
    lut[(uint8_t)' '] = 8;
    lut[(uint8_t)'\t'] = 8;
    lut[(uint8_t)'\n'] = 8;
    lut[(uint8_t)'\r'] = 8;
}

/* Stage 1: Branch-minimized 32-byte SWAR structural scanner. */
static int scan_structural(const uint8_t *buf, int len, const uint8_t lut[256], int *tape) {
    int tape_len = 0;
    uint32_t prev_esc = 0;
    uint32_t prev_in_str = 0;
    uint32_t prev_scalar = 0;
    int blocks = len / BLOCK_BYTES;

    for (int blk = 0; blk < blocks; blk++) {
        int base = blk * BLOCK_BYTES;
        uint32_t quote_m = 0;
        uint32_t bs_m = 0;
        uint32_t struct_m = 0;
        uint32_t ws_m = 0;
        for (int lane = 0; lane < BLOCK_BYTES; lane++) {
            uint32_t c = (uint32_t)lut[buf[base + lane]];
            quote_m |= (c & 1U) << lane;
            bs_m |= ((c >> 1) & 1U) << lane;
            struct_m |= ((c >> 2) & 1U) << lane;
            ws_m |= ((c >> 3) & 1U) << lane;
        }
        uint32_t bs = bs_m & ~prev_esc;
        uint32_t starts = bs & ~(bs << 1);
        uint32_t even_starts = starts & EVEN_BITS;
        uint32_t odd_starts = starts & ODD_BITS;
        uint32_t even_run = (bs + even_starts) ^ bs;
        uint64_t odd_sum = (uint64_t)bs + (uint64_t)odd_starts;
        uint32_t odd_run = ((uint32_t)(odd_sum & U32_MASK)) ^ bs;
        uint32_t escaped = prev_esc | (even_run & ODD_BITS) | (odd_run & EVEN_BITS);
        prev_esc = (uint32_t)(odd_sum >> 32);

        uint32_t unesc_q = quote_m & ~escaped;
        uint32_t s = unesc_q;
        s ^= s << 1;
        s ^= s << 2;
        s ^= s << 4;
        s ^= s << 8;
        s ^= s << 16;
        uint32_t in_str = s ^ (prev_in_str != 0U ? U32_MASK : 0U);
        prev_in_str = (in_str >> 31) & 1U;

        uint32_t not_str = ~in_str;
        uint32_t op = struct_m & not_str;
        uint32_t non_q = ~(struct_m | ws_m | quote_m) & not_str;
        uint32_t follows_sc = (non_q << 1) | prev_scalar;
        uint32_t scalar_start = non_q & ~follows_sc;
        prev_scalar = (non_q >> 31) & 1U;
        uint32_t str_start = unesc_q & in_str;
        uint32_t m = op | str_start | scalar_start;

        while (m != 0U) {
            uint32_t lsb = m & (m ^ (m - 1U));
            uint32_t tz = (uint32_t)DEBRUIJN_LUT[((lsb * DEBRUIJN_MUL) >> 27) & 31U];
            tape[tape_len++] = base + (int)tz;
            m &= m - 1U;
        }
    }
    return tape_len;
}

static inline int hex_val(uint8_t b) {
    if (b >= (uint8_t)'0' && b <= (uint8_t)'9') { return (int)(b - (uint8_t)'0'); }
    if (b >= (uint8_t)'a' && b <= (uint8_t)'f') { return (int)(b - (uint8_t)'a') + 10; }
    if (b >= (uint8_t)'A' && b <= (uint8_t)'F') { return (int)(b - (uint8_t)'A') + 10; }
    return -1;
}

/* Decode JSON string starting at opening quote off, folding decoded bytes into *h_io. */
static int64_t decode_string_hash(const uint8_t *buf, int len, int off, Hash64 *h_io, int *ok_io) {
    Hash64 h = *h_io;
    int i = off + 1;
    int64_t dlen = 0;
    while (i < len) {
        uint8_t b = buf[i];
        if (b == (uint8_t)'"') {
            *h_io = fnv_i64(h, dlen);
            return dlen;
        }
        if (b == (uint8_t)'\\') {
            i++;
            if (i >= len) { *ok_io = 0; return dlen; }
            uint8_t e = buf[i];
            uint32_t out_b = (uint32_t)e;
            if (e == (uint8_t)'n') { out_b = 10U; }
            else if (e == (uint8_t)'t') { out_b = 9U; }
            else if (e == (uint8_t)'r') { out_b = 13U; }
            else if (e == (uint8_t)'b') { out_b = 8U; }
            else if (e == (uint8_t)'f') { out_b = 12U; }
            else if (e == (uint8_t)'u' && i + 4 < len) {
                int d0 = hex_val(buf[i + 1]);
                int d1 = hex_val(buf[i + 2]);
                int d2 = hex_val(buf[i + 3]);
                int d3 = hex_val(buf[i + 4]);
                if (d0 < 0 || d1 < 0 || d2 < 0 || d3 < 0) { *ok_io = 0; return dlen; }
                int cp = (d0 << 12) | (d1 << 8) | (d2 << 4) | d3;
                out_b = (uint32_t)(cp & 255);
                i += 4;
            }
            h = fnv_byte(h, out_b);
            dlen++;
            i++;
        } else {
            h = fnv_byte(h, (uint32_t)b);
            dlen++;
            i++;
        }
    }
    *ok_io = 0;
    return dlen;
}

/* Parse deterministic IEEE-754 f64 number at buf[off..], updating num_sum and num_hash. */
static void parse_number_agg(const uint8_t *buf, int len, int off, AggState *st) {
    int i = off;
    int neg = 0;
    if (i < len && buf[i] == (uint8_t)'-') {
        neg = 1;
        i++;
    }
    int64_t mant = 0;
    int digits = 0;
    while (i < len && buf[i] >= (uint8_t)'0' && buf[i] <= (uint8_t)'9') {
        if (digits < 15) {
            mant = mant * 10 + (int64_t)(buf[i] - (uint8_t)'0');
            digits++;
        }
        i++;
    }
    if (digits == 0) { st->ok = 0; return; }
    int frac_digits = 0;
    if (i < len && buf[i] == (uint8_t)'.') {
        i++;
        while (i < len && buf[i] >= (uint8_t)'0' && buf[i] <= (uint8_t)'9') {
            if (digits < 15) {
                mant = mant * 10 + (int64_t)(buf[i] - (uint8_t)'0');
                digits++;
                frac_digits++;
            }
            i++;
        }
    }
    int exp_val = 0;
    if (i < len && (buf[i] == (uint8_t)'e' || buf[i] == (uint8_t)'E')) {
        i++;
        int exp_neg = 0;
        if (i < len && buf[i] == (uint8_t)'-') { exp_neg = 1; i++; }
        else if (i < len && buf[i] == (uint8_t)'+') { i++; }
        while (i < len && buf[i] >= (uint8_t)'0' && buf[i] <= (uint8_t)'9') {
            if (exp_val < 9) { exp_val = exp_val * 10 + (int)(buf[i] - (uint8_t)'0'); }
            i++;
        }
        if (exp_neg != 0) { exp_val = -exp_val; }
    }
    int net_exp = exp_val - frac_digits;
    double val = (double)mant;
    if (net_exp > 0) {
        int e = net_exp > 9 ? 9 : net_exp;
        val = val * POW10_TBL[e];
    } else if (net_exp < 0) {
        int e = (-net_exp) > 9 ? 9 : (-net_exp);
        val = val / POW10_TBL[e];
    }
    if (neg != 0) { val = -val; }
    st->nums++;
    st->num_sum += val;
    Hash64 h = fnv_i64(st->num_hash, mant);
    h = fnv_u32(h, (uint32_t)(neg + 1));
    h = fnv_i64(h, (int64_t)net_exp);
    st->num_hash = h;
}

static void agg_value(const uint8_t *buf, int len, const int *tape, int tape_len, int depth, AggState *st);

static void agg_object(const uint8_t *buf, int len, const int *tape, int tape_len, int depth, AggState *st) {
    st->objs++;
    st->pos++;
    if (st->pos < tape_len && buf[tape[st->pos]] == (uint8_t)'}') {
        st->pos++;
        return;
    }
    while (st->ok != 0 && st->pos < tape_len) {
        int koff = tape[st->pos];
        if (buf[koff] != (uint8_t)'"') { st->ok = 0; return; }
        int64_t klen = decode_string_hash(buf, len, koff, &st->key_hash, &st->ok);
        st->keys++;
        st->str_bytes += klen;
        st->pos++;
        if (st->pos >= tape_len || buf[tape[st->pos]] != (uint8_t)':') { st->ok = 0; return; }
        st->pos++;
        agg_value(buf, len, tape, tape_len, depth + 1, st);
        if (st->ok == 0 || st->pos >= tape_len) { st->ok = 0; return; }
        uint8_t sep = buf[tape[st->pos]];
        if (sep == (uint8_t)',') {
            st->pos++;
        } else if (sep == (uint8_t)'}') {
            st->pos++;
            return;
        } else {
            st->ok = 0;
            return;
        }
    }
}

static void agg_array(const uint8_t *buf, int len, const int *tape, int tape_len, int depth, AggState *st) {
    st->arrs++;
    st->pos++;
    if (st->pos < tape_len && buf[tape[st->pos]] == (uint8_t)']') {
        st->pos++;
        return;
    }
    while (st->ok != 0 && st->pos < tape_len) {
        agg_value(buf, len, tape, tape_len, depth + 1, st);
        if (st->ok == 0 || st->pos >= tape_len) { st->ok = 0; return; }
        uint8_t sep = buf[tape[st->pos]];
        if (sep == (uint8_t)',') {
            st->pos++;
        } else if (sep == (uint8_t)']') {
            st->pos++;
            return;
        } else {
            st->ok = 0;
            return;
        }
    }
}

static void agg_value(const uint8_t *buf, int len, const int *tape, int tape_len, int depth, AggState *st) {
    if (st->ok == 0 || st->pos >= tape_len || depth > MAX_DEPTH_LIMIT) {
        st->ok = 0;
        return;
    }
    if ((int64_t)depth > st->max_depth) { st->max_depth = (int64_t)depth; }
    int off = tape[st->pos];
    uint8_t b = buf[off];
    if (b == (uint8_t)'{') {
        agg_object(buf, len, tape, tape_len, depth, st);
    } else if (b == (uint8_t)'[') {
        agg_array(buf, len, tape, tape_len, depth, st);
    } else if (b == (uint8_t)'"') {
        int64_t slen = decode_string_hash(buf, len, off, &st->str_hash, &st->ok);
        st->strs++;
        st->str_bytes += slen;
        st->pos++;
    } else if (b == (uint8_t)'t') {
        if (off + 3 < len && buf[off + 1] == (uint8_t)'r' && buf[off + 2] == (uint8_t)'u' &&
            buf[off + 3] == (uint8_t)'e') {
            st->bools++;
            st->str_hash = fnv_byte(st->str_hash, 1U);
            st->pos++;
        } else {
            st->ok = 0;
        }
    } else if (b == (uint8_t)'f') {
        if (off + 4 < len && buf[off + 1] == (uint8_t)'a' && buf[off + 2] == (uint8_t)'l' &&
            buf[off + 3] == (uint8_t)'s' && buf[off + 4] == (uint8_t)'e') {
            st->bools++;
            st->str_hash = fnv_byte(st->str_hash, 2U);
            st->pos++;
        } else {
            st->ok = 0;
        }
    } else if (b == (uint8_t)'n') {
        if (off + 3 < len && buf[off + 1] == (uint8_t)'u' && buf[off + 2] == (uint8_t)'l' &&
            buf[off + 3] == (uint8_t)'l') {
            st->nulls++;
            st->str_hash = fnv_byte(st->str_hash, 3U);
            st->pos++;
        } else {
            st->ok = 0;
        }
    } else {
        parse_number_agg(buf, len, off, st);
        st->pos++;
    }
}

int main(void) {
    uint8_t *buf = (uint8_t *)malloc((size_t)DOC_BYTES);
    int *tape = (int *)malloc((size_t)MAX_TAPE * sizeof(int));
    if (buf == NULL || tape == NULL) {
        free(buf);
        free(tape);
        return 1;
    }
    uint8_t lut[256];
    init_class_lut(lut);
    GenInfo gen = generate_json_doc(buf);

    int64_t tot_tokens = 0;
    int64_t tot_objs = 0;
    int64_t tot_arrs = 0;
    int64_t tot_keys = 0;
    int64_t tot_strs = 0;
    int64_t tot_nums = 0;
    int64_t tot_bools = 0;
    int64_t tot_nulls = 0;
    int64_t max_depth = 0;
    int64_t tot_str_bytes = 0;
    double tot_num_sum = 0.0;
    Hash64 key_h = fnv_init();
    Hash64 num_h = fnv_init();
    Hash64 str_h = fnv_init();
    int all_ok = (gen.len == DOC_BYTES) ? 1 : 0;

    for (int p = 0; p < PASSES; p++) {
        for (int k = 0; k < gen.patch_cnt; k++) {
            buf[gen.patches[k]] = (uint8_t)('1' + ((p + k * 3) % 9));
        }
        int tape_len = scan_structural(buf, DOC_BYTES, lut, tape);
        AggState st;
        memset(&st, 0, sizeof(st));
        st.ok = 1;
        st.key_hash = key_h;
        st.num_hash = num_h;
        st.str_hash = str_h;
        agg_value(buf, DOC_BYTES, tape, tape_len, 1, &st);
        if (st.ok == 0 || st.pos != tape_len) { all_ok = 0; }
        tot_tokens += (int64_t)tape_len;
        tot_objs += st.objs;
        tot_arrs += st.arrs;
        tot_keys += st.keys;
        tot_strs += st.strs;
        tot_nums += st.nums;
        tot_bools += st.bools;
        tot_nulls += st.nulls;
        if (st.max_depth > max_depth) { max_depth = st.max_depth; }
        tot_str_bytes += st.str_bytes;
        tot_num_sum += st.num_sum;
        key_h = st.key_hash;
        num_h = st.num_hash;
        str_h = st.str_hash;
    }

    int64_t num_sum_q = (int64_t)llround(tot_num_sum * 100.0);
    Hash64 all_h = fnv_init();
    all_h = fnv_i64(all_h, tot_tokens);
    all_h = fnv_i64(all_h, tot_objs);
    all_h = fnv_i64(all_h, tot_arrs);
    all_h = fnv_i64(all_h, tot_keys);
    all_h = fnv_i64(all_h, tot_strs);
    all_h = fnv_i64(all_h, tot_nums);
    all_h = fnv_i64(all_h, tot_bools);
    all_h = fnv_i64(all_h, tot_nulls);
    all_h = fnv_i64(all_h, max_depth);
    all_h = fnv_i64(all_h, tot_str_bytes);
    all_h = fnv_i64(all_h, num_sum_q);
    all_h = fnv_u32(fnv_u32(all_h, key_h.hi), key_h.lo);
    all_h = fnv_u32(fnv_u32(all_h, num_h.hi), num_h.lo);
    all_h = fnv_u32(fnv_u32(all_h, str_h.hi), str_h.lo);

    printf(
        "json_simd_scanner bytes=%d passes=%d struct_tokens=%lld objs=%lld arrs=%lld "
        "keys=%lld strs=%lld nums=%lld bools=%lld nulls=%lld max_depth=%lld "
        "str_bytes=%lld num_sum_q=%lld key_fnv64=%08x%08x num_fnv64=%08x%08x "
        "str_fnv64=%08x%08x all_fnv64=%08x%08x verify=%d/1\n",
        DOC_BYTES, PASSES, (long long)tot_tokens, (long long)tot_objs, (long long)tot_arrs,
        (long long)tot_keys, (long long)tot_strs, (long long)tot_nums, (long long)tot_bools,
        (long long)tot_nulls, (long long)max_depth, (long long)tot_str_bytes,
        (long long)num_sum_q, key_h.hi, key_h.lo, num_h.hi, num_h.lo, str_h.hi, str_h.lo,
        all_h.hi, all_h.lo, all_ok
    );

    free(buf);
    free(tape);
    return 0;
}
