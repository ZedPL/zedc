/*
 * POSIX `tr -c -s` Character-Class Complement & Squeeze Translator Benchmark (C99).
 *
 * Streams 4 MiB (4,194,304 bytes) of deterministic synthetic ASCII input per scale
 * unit through four POSIX `tr -c -s` rules parsed from character-class specs
 * (`[:alnum:]`, `[:alpha:]`, `[:xdigit:]`, `[:lower:][:upper:][:digit:]`),
 * maintaining streaming squeeze state across 64 KiB chunk boundaries and reporting
 * output byte count and 64-bit FNV-1a checksum.
 *
 * Bit-exact C99 counterpart to `coreutils_tr_class_complement.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    CHUNK_LEN = 65536,
    CHUNKS_PER_RULE = 16,
    NUM_RULES = 4,
    STREAM_BYTES = CHUNK_LEN * CHUNKS_PER_RULE * NUM_RULES,
    LUT_LEN = 256,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 135792468,
    SEED_STRIDE = 196613
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t out_len;
    int64_t prev_out;
    int64_t translated;
    int64_t squeezed;
} ChunkResult;

typedef struct {
    int64_t in_bytes;
    int64_t out_bytes;
    int64_t translated;
    int64_t squeezed;
    int64_t verify_err;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_byte(U64 h, int64_t byte_val) {
    uint64_t byte = (uint64_t)(byte_val & 255);
    uint64_t x = h.lo ^ byte;
    uint64_t prod = x * 435ULL;
    uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
    h.hi = nh;
    h.lo = prod & M32;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h = fnv_byte(h, (int64_t)((uv >> (k * 8)) & 255ULL));
    }
    return h;
}

static U64 fnv_buf(U64 h, const int64_t *buf, int64_t len) {
    for (int64_t i = 0; i < len; ++i) {
        h = fnv_byte(h, buf[i]);
    }
    return fnv_i64(h, len);
}

static int64_t gen_ascii_byte(int64_t s, int64_t prev, int64_t idx) {
    int64_t pick = (s >> 8) & 15;
    int64_t payload = s >> 12;
    if (idx > 0 && pick < 4) {
        return prev;
    }
    if (pick < 8) {
        return 97 + (payload % 26);
    }
    if (pick < 10) {
        return 65 + (payload % 26);
    }
    if (pick == 10) {
        return 48 + (payload % 10);
    }
    if (pick == 11 || pick == 12) {
        int64_t ws = payload & 3;
        if (ws == 1) {
            return 9;
        }
        if (ws == 2) {
            return 10;
        }
        if (ws == 3) {
            return 13;
        }
        return 32;
    }
    if (pick == 13 || pick == 14) {
        int64_t p = payload % 32;
        if (p < 15) {
            return 33 + p;
        }
        if (p < 22) {
            return 58 + (p - 15);
        }
        if (p < 28) {
            return 91 + (p - 22);
        }
        return 123 + (p - 28);
    }
    int64_t c = payload & 31;
    return c == 0 ? 127 : c;
}

static void fill_ascii_chunk(int64_t *buf, int64_t len, int64_t chunk_seq) {
    int64_t s = lcg_next((SEED_BASE + chunk_seq * SEED_STRIDE) & M31);
    int64_t prev = 32;
    for (int64_t i = 0; i < len; ++i) {
        s = lcg_next(s);
        int64_t b = gen_ascii_byte(s, prev, i);
        buf[i] = b;
        prev = b;
    }
}

static int64_t posix_class_match(int64_t cls_id, int64_t b) {
    int64_t is_upper = (b >= 65 && b <= 90) ? 1 : 0;
    int64_t is_lower = (b >= 97 && b <= 122) ? 1 : 0;
    int64_t is_digit = (b >= 48 && b <= 57) ? 1 : 0;
    int64_t is_alpha = (is_upper || is_lower) ? 1 : 0;
    int64_t is_alnum = (is_alpha || is_digit) ? 1 : 0;
    int64_t is_graph = (b >= 33 && b <= 126) ? 1 : 0;
    if (cls_id == 0) {
        return is_alnum;
    }
    if (cls_id == 1) {
        return is_alpha;
    }
    if (cls_id == 2) {
        return (b == 32 || b == 9) ? 1 : 0;
    }
    if (cls_id == 3) {
        return (b <= 31 || b == 127) ? 1 : 0;
    }
    if (cls_id == 4) {
        return is_digit;
    }
    if (cls_id == 5) {
        return is_graph;
    }
    if (cls_id == 6) {
        return is_lower;
    }
    if (cls_id == 7) {
        return (b >= 32 && b <= 126) ? 1 : 0;
    }
    if (cls_id == 8) {
        return (is_graph && !is_alnum) ? 1 : 0;
    }
    if (cls_id == 9) {
        return ((b >= 9 && b <= 13) || b == 32) ? 1 : 0;
    }
    if (cls_id == 10) {
        return is_upper;
    }
    if (cls_id == 11) {
        return (is_digit || (b >= 65 && b <= 70) || (b >= 97 && b <= 102)) ? 1 : 0;
    }
    return 0;
}

static int64_t match_prefix_at(const char *s, int64_t pos, int64_t slen, const char *lit) {
    int64_t llen = (int64_t)strlen(lit);
    if (pos + llen > slen) {
        return 0;
    }
    for (int64_t i = 0; i < llen; ++i) {
        if (s[pos + i] != lit[i]) {
            return 0;
        }
    }
    return llen;
}

static int64_t decode_escape(int64_t ch) {
    if (ch == 'n') {
        return 10;
    }
    if (ch == 't') {
        return 9;
    }
    if (ch == 'r') {
        return 13;
    }
    if (ch == 'v') {
        return 11;
    }
    if (ch == 'f') {
        return 12;
    }
    return ch;
}

static int64_t expand_spec(const char *spec, int64_t *out_vals, int64_t cap) {
    static const char *const CLASSES[12] = {
        "[:alnum:]", "[:alpha:]", "[:blank:]", "[:cntrl:]",
        "[:digit:]", "[:graph:]", "[:lower:]", "[:print:]",
        "[:punct:]", "[:space:]", "[:upper:]", "[:xdigit:]"
    };
    int64_t slen = (int64_t)strlen(spec);
    int64_t pos = 0;
    int64_t count = 0;
    while (pos < slen) {
        int64_t matched_cls = -1;
        int64_t matched_len = 0;
        if (spec[pos] == '[' && pos + 1 < slen && spec[pos + 1] == ':') {
            for (int64_t cid = 0; cid < 12; ++cid) {
                int64_t mlen = match_prefix_at(spec, pos, slen, CLASSES[cid]);
                if (mlen > 0) {
                    matched_cls = cid;
                    matched_len = mlen;
                    break;
                }
            }
        }
        if (matched_cls >= 0) {
            for (int64_t b = 0; b < LUT_LEN; ++b) {
                if (posix_class_match(matched_cls, b) != 0 && count < cap) {
                    out_vals[count] = b;
                    count += 1;
                }
            }
            pos += matched_len;
        } else {
            int64_t b0 = (int64_t)(unsigned char)spec[pos];
            int64_t next_pos = pos + 1;
            if (b0 == '\\' && pos + 1 < slen) {
                b0 = decode_escape((int64_t)(unsigned char)spec[pos + 1]);
                next_pos = pos + 2;
            }
            if (next_pos + 1 < slen && spec[next_pos] == '-') {
                int64_t b1 = (int64_t)(unsigned char)spec[next_pos + 1];
                int64_t after_range = next_pos + 2;
                if (b1 == '\\' && next_pos + 2 < slen) {
                    b1 = decode_escape((int64_t)(unsigned char)spec[next_pos + 2]);
                    after_range = next_pos + 3;
                }
                if (b0 <= b1) {
                    for (int64_t b = b0; b <= b1; ++b) {
                        if (count < cap) {
                            out_vals[count] = b;
                            count += 1;
                        }
                    }
                    pos = after_range;
                } else {
                    if (count < cap) {
                        out_vals[count] = b0;
                        count += 1;
                    }
                    pos = next_pos;
                }
            } else {
                if (count < cap) {
                    out_vals[count] = b0;
                    count += 1;
                }
                pos = next_pos;
            }
        }
    }
    return count;
}

static void build_tr_cs_tables(
    const char *set1_spec,
    const char *set2_spec,
    int64_t *xlate,
    int64_t *sqz_lut
) {
    int64_t set1_vals[512];
    int64_t set2_vals[512];
    int64_t in_set1[LUT_LEN];
    int64_t n1 = expand_spec(set1_spec, set1_vals, 512);
    int64_t n2 = expand_spec(set2_spec, set2_vals, 512);

    for (int64_t b = 0; b < LUT_LEN; ++b) {
        in_set1[b] = 0;
        xlate[b] = b;
        sqz_lut[b] = 0;
    }
    for (int64_t i = 0; i < n1; ++i) {
        int64_t b = set1_vals[i];
        if (b >= 0 && b < LUT_LEN) {
            in_set1[b] = 1;
        }
    }
    if (n2 > 0) {
        int64_t k = 0;
        for (int64_t b = 0; b < LUT_LEN; ++b) {
            if (in_set1[b] == 0) {
                int64_t idx = k < n2 ? k : (n2 - 1);
                xlate[b] = set2_vals[idx];
                k += 1;
            }
        }
        for (int64_t i = 0; i < n2; ++i) {
            int64_t v = set2_vals[i];
            if (v >= 0 && v < LUT_LEN) {
                sqz_lut[v] = 1;
            }
        }
    }
}

static ChunkResult tr_cs_chunk(
    const int64_t *in_buf,
    int64_t *out_buf,
    int64_t len,
    const int64_t *xlate,
    const int64_t *sqz_lut,
    int64_t prev0
) {
    int64_t prev = prev0;
    int64_t w = 0;
    int64_t translated = 0;
    int64_t squeezed = 0;
    for (int64_t i = 0; i < len; ++i) {
        int64_t orig = in_buf[i];
        int64_t b = xlate[orig];
        if (b != orig) {
            translated += 1;
        }
        if (b == prev && sqz_lut[b] != 0) {
            squeezed += 1;
        } else {
            out_buf[w] = b;
            w += 1;
            prev = b;
        }
    }
    ChunkResult r = {w, prev, translated, squeezed};
    return r;
}

static int64_t verify_tr_cs_chunk(
    const int64_t *out_buf,
    int64_t out_len,
    const int64_t *sqz_lut,
    int64_t prev_before
) {
    int64_t errs = 0;
    if (out_len > 0) {
        int64_t first = out_buf[0];
        if (first == prev_before && sqz_lut[first] != 0) {
            errs += 1;
        }
    }
    for (int64_t i = 1; i < out_len; ++i) {
        int64_t b = out_buf[i];
        if (b == out_buf[i - 1] && sqz_lut[b] != 0) {
            errs += 1;
        }
    }
    return errs;
}

static void run_rule_stream(
    int64_t scale_id,
    int64_t rule_id,
    int64_t *in_buf,
    int64_t *out_buf,
    int64_t *xlate,
    int64_t *sqz_lut,
    BenchSummary *sum
) {
    static const char *const SET1_SPECS[NUM_RULES] = {
        "[:alnum:]",
        "[:alpha:]\\n",
        "[:xdigit:]",
        "[:lower:][:upper:][:digit:]_-\\n"
    };
    static const char *const SET2_SPECS[NUM_RULES] = {
        "\\n",
        " ",
        ":",
        "_"
    };

    build_tr_cs_tables(SET1_SPECS[rule_id], SET2_SPECS[rule_id], xlate, sqz_lut);

    int64_t prev_out = -1;
    int64_t base_seq = (scale_id * (int64_t)NUM_RULES + rule_id) * (int64_t)CHUNKS_PER_RULE;
    for (int64_t c = 0; c < CHUNKS_PER_RULE; ++c) {
        fill_ascii_chunk(in_buf, CHUNK_LEN, base_seq + c);
        ChunkResult r = tr_cs_chunk(in_buf, out_buf, CHUNK_LEN, xlate, sqz_lut, prev_out);
        sum->h = fnv_buf(sum->h, out_buf, r.out_len);
        sum->in_bytes += CHUNK_LEN;
        sum->out_bytes += r.out_len;
        sum->translated += r.translated;
        sum->squeezed += r.squeezed;
        sum->verify_err += verify_tr_cs_chunk(out_buf, r.out_len, sqz_lut, prev_out);
        if (r.out_len + r.squeezed != CHUNK_LEN) {
            sum->verify_err += 1;
        }
        prev_out = r.prev_out;
    }
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);

    int64_t *in_buf = (int64_t *)calloc((size_t)CHUNK_LEN, sizeof(int64_t));
    int64_t *out_buf = (int64_t *)calloc((size_t)CHUNK_LEN, sizeof(int64_t));
    int64_t *xlate = (int64_t *)calloc((size_t)LUT_LEN, sizeof(int64_t));
    int64_t *sqz_lut = (int64_t *)calloc((size_t)LUT_LEN, sizeof(int64_t));
    if (!in_buf || !out_buf || !xlate || !sqz_lut) {
        free(in_buf);
        free(out_buf);
        free(xlate);
        free(sqz_lut);
        return 1;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t s = 0; s < scale; ++s) {
        for (int64_t r = 0; r < NUM_RULES; ++r) {
            run_rule_stream(s, r, in_buf, out_buf, xlate, sqz_lut, &sum);
        }
    }

    free(in_buf);
    free(out_buf);
    free(xlate);
    free(sqz_lut);

    U64 hf = sum.h;
    hf = fnv_i64(hf, scale);
    hf = fnv_i64(hf, sum.in_bytes);
    hf = fnv_i64(hf, sum.out_bytes);
    hf = fnv_i64(hf, sum.translated);
    hf = fnv_i64(hf, sum.squeezed);

    int64_t ok = (sum.verify_err == 0 && sum.in_bytes == (int64_t)STREAM_BYTES * scale &&
                  sum.out_bytes > 0 && sum.out_bytes < sum.in_bytes &&
                  sum.translated > 0 && sum.squeezed > 0)
                     ? 1
                     : 0;

    printf(
        "coreutils_tr_class_complement scale=%" PRId64 " in_bytes=%" PRId64
        " out_bytes=%" PRId64 " translated=%" PRId64 " squeezed=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        sum.in_bytes,
        sum.out_bytes,
        sum.translated,
        sum.squeezed,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
