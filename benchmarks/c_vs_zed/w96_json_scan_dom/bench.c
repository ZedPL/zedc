/*
 * Zero-Copy Structural JSON Lexer & Tape/DOM Scanner Benchmark (C99 Reference).
 *
 * Deterministically synthesizes a 512 KiB RFC 8259 JSON document in memory and
 * runs 16 passes of a zero-copy structural lexer + flat jump-linked tape builder
 * followed by a tape/DOM query pass, printing exact token/object/number/string
 * counts, value sums, and a split-32 64-bit FNV-1a checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    TARGET_BYTES = 524288,
    DEFAULT_REPS = 16,
    SEED_INIT = 1337911,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    LCG_MOD = 2147483647,
    MAX_STACK = 64,
    TOK_LBRACE = 1,
    TOK_RBRACE = 2,
    TOK_LBRACK = 3,
    TOK_RBRACK = 4,
    TOK_COLON = 5,
    TOK_COMMA = 6,
    TOK_STR = 7,
    TOK_NUM = 8,
    TOK_TRUE = 9,
    TOK_FALSE = 10,
    TOK_NULL = 11
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} ByteBuf;

typedef struct {
    int64_t *tag;
    int64_t *a;
    int64_t *b;
    int64_t cap;
    int64_t len;
    int64_t objects;
    int64_t arrays;
    int64_t numbers;
    int64_t strings;
    int64_t bools;
    int64_t nulls;
    int64_t escapes;
    int64_t max_depth;
    int64_t value_sum;
    int64_t str_bytes;
    int ok;
} TapeResult;

typedef struct {
    int64_t score_sum;
    int64_t delta_sum;
    int64_t score_cnt;
    int64_t link_ok;
    Hash64 hash;
} QueryResult;

static int64_t lcg_next(int64_t s) {
    return (s * (int64_t)LCG_MUL + (int64_t)LCG_INC) % (int64_t)LCG_MOD;
}

static Hash64 hash64_init(void) {
    Hash64 h = { 3421674724u, 2216829733u };
    return h;
}

static Hash64 fnv64_byte(Hash64 h, uint32_t b) {
    uint64_t lo_x = (uint64_t)(h.lo ^ (b & 255u));
    uint64_t lo_prod = lo_x * 435u;
    uint64_t carry = lo_prod >> 32;
    uint64_t hi_shl = (lo_x & 16777215u) * 256u;
    Hash64 out;
    out.hi = (uint32_t)(((uint64_t)h.hi * 435u + carry + hi_shl) & 4294967295u);
    out.lo = (uint32_t)(lo_prod & 4294967295u);
    return out;
}

static Hash64 fnv64_i32(Hash64 h, int64_t v) {
    uint32_t u = (uint32_t)((uint64_t)v & 4294967295u);
    h = fnv64_byte(h, u & 255u);
    h = fnv64_byte(h, (u >> 8) & 255u);
    h = fnv64_byte(h, (u >> 16) & 255u);
    h = fnv64_byte(h, (u >> 24) & 255u);
    return h;
}

static void buf_reserve(ByteBuf *b, size_t extra) {
    if (b->len + extra <= b->cap) {
        return;
    }
    size_t ncap = b->cap == 0 ? 65536 : b->cap * 2;
    while (ncap < b->len + extra) {
        ncap *= 2;
    }
    uint8_t *nd = (uint8_t *)realloc(b->data, ncap);
    if (!nd) {
        exit(2);
    }
    b->data = nd;
    b->cap = ncap;
}

static void buf_push_str(ByteBuf *b, const char *s) {
    size_t n = strlen(s);
    buf_reserve(b, n);
    memcpy(b->data + b->len, s, n);
    b->len += n;
}

static void buf_push_int(ByteBuf *b, int64_t v) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%lld", (long long)v);
    if (n > 0) {
        buf_reserve(b, (size_t)n);
        memcpy(b->data + b->len, tmp, (size_t)n);
        b->len += (size_t)n;
    }
}

static int64_t append_record(ByteBuf *b, int64_t rec_id, int64_t seed0) {
    int64_t s1 = lcg_next(seed0);
    int64_t s2 = lcg_next(s1);
    int64_t s3 = lcg_next(s2);
    int64_t s4 = lcg_next(s3);
    int64_t s5 = lcg_next(s4);
    int64_t s6 = lcg_next(s5);
    int64_t s7 = lcg_next(s6);
    int64_t s8 = lcg_next(s7);
    int64_t s9 = lcg_next(s8);
    int64_t s10 = lcg_next(s9);

    int64_t k = s1 % 4;
    const char *kind = k == 0 ? "metric" : (k == 1 ? "trace" : (k == 2 ? "audit" : "alert"));
    int64_t score = (s3 % 10000) - 2500;
    int64_t delta = (s4 % 2001) - 1000;
    int64_t tier = (s5 % 5) + 1;
    int64_t v0 = (s7 % 500) - 200;
    int64_t v1 = (s8 % 500) - 200;
    int64_t v2 = (s9 % 500) - 200;
    int64_t v3 = (s10 % 500) - 200;

    if (rec_id > 0) {
        buf_push_str(b, ",\n");
    }
    buf_push_str(b, "{\"id\":");
    buf_push_int(b, rec_id);
    buf_push_str(b, ",\"kind\":\"");
    buf_push_str(b, kind);
    buf_push_str(b, "\",\"ok\":");
    buf_push_str(b, (s2 % 3) != 0 ? "true" : "false");
    buf_push_str(b, ",\"score\":");
    buf_push_int(b, score);
    buf_push_str(b, ",\"delta\":");
    buf_push_int(b, delta);
    buf_push_str(b, ",\"tags\":[\"");
    buf_push_str(b, (rec_id % 2) == 0 ? "alpha" : "beta");
    buf_push_str(b, "\",\"");
    buf_push_str(b, (rec_id % 4) == 0 ? "esc\\\"q\\n" : ((rec_id % 4) == 2 ? "p\\\\t\\t1" : "plain"));
    buf_push_str(b, "\"],\"meta\":{\"tier\":");
    buf_push_int(b, tier);
    buf_push_str(b, ",\"active\":");
    buf_push_str(b, (s5 % 2) == 0 ? "true" : "false");
    buf_push_str(b, ",\"note\":");
    if ((s6 % 3) == 0) {
        buf_push_str(b, "null");
    } else if ((s6 % 3) == 1) {
        buf_push_str(b, "\"ok_note\"");
    } else {
        buf_push_str(b, "\"warn\\\"0\"");
    }
    buf_push_str(b, "},\"vals\":[");
    buf_push_int(b, v0);
    buf_push_str(b, ",");
    buf_push_int(b, v1);
    buf_push_str(b, ",");
    buf_push_int(b, v2);
    buf_push_str(b, ",");
    buf_push_int(b, v3);
    buf_push_str(b, "]}");
    return s10;
}

static ByteBuf build_json_doc(void) {
    ByteBuf b = { NULL, 0, 0 };
    buf_reserve(&b, TARGET_BYTES + 1024);
    buf_push_str(&b, "{\"schema\":\"w96_json_scan_dom\",\"version\":1,\"records\":[\n");
    int64_t seed = SEED_INIT;
    int64_t rec_id = 0;
    while ((int64_t)b.len < TARGET_BYTES) {
        seed = append_record(&b, rec_id, seed);
        rec_id++;
    }
    buf_push_str(&b, "\n]}\n");
    return b;
}

static void scan_json_tape(const uint8_t *buf, int64_t n, TapeResult *tr, int64_t *stk) {
    int64_t pos = 0;
    int64_t tlen = 0;
    int64_t sp = 0;
    int64_t depth = 0;
    int64_t max_depth = 0;
    int64_t objects = 0;
    int64_t arrays = 0;
    int64_t numbers = 0;
    int64_t strings = 0;
    int64_t bools = 0;
    int64_t nulls = 0;
    int64_t escapes = 0;
    int64_t value_sum = 0;
    int64_t str_bytes = 0;
    int ok = 1;

    while (pos < n && ok) {
        uint8_t c = buf[pos];
        if (c == ' ' || c == '\n' || c == '\r' || c == '\t') {
            pos++;
            continue;
        }
        if (tlen >= tr->cap) {
            ok = 0;
            break;
        }
        if (c == '{') {
            if (sp >= MAX_STACK) {
                ok = 0;
                break;
            }
            stk[sp++] = tlen;
            depth++;
            if (depth > max_depth) {
                max_depth = depth;
            }
            objects++;
            tr->tag[tlen] = TOK_LBRACE;
            tr->a[tlen] = 0;
            tr->b[tlen] = depth;
            tlen++;
            pos++;
        } else if (c == '}') {
            if (sp <= 0) {
                ok = 0;
                break;
            }
            int64_t open_idx = stk[--sp];
            depth--;
            tr->a[open_idx] = tlen;
            tr->tag[tlen] = TOK_RBRACE;
            tr->a[tlen] = open_idx;
            tr->b[tlen] = depth;
            tlen++;
            pos++;
        } else if (c == '[') {
            if (sp >= MAX_STACK) {
                ok = 0;
                break;
            }
            stk[sp++] = tlen;
            depth++;
            if (depth > max_depth) {
                max_depth = depth;
            }
            arrays++;
            tr->tag[tlen] = TOK_LBRACK;
            tr->a[tlen] = 0;
            tr->b[tlen] = depth;
            tlen++;
            pos++;
        } else if (c == ']') {
            if (sp <= 0) {
                ok = 0;
                break;
            }
            int64_t open_idx = stk[--sp];
            depth--;
            tr->a[open_idx] = tlen;
            tr->tag[tlen] = TOK_RBRACK;
            tr->a[tlen] = open_idx;
            tr->b[tlen] = depth;
            tlen++;
            pos++;
        } else if (c == ':') {
            tr->tag[tlen] = TOK_COLON;
            tr->a[tlen] = pos;
            tr->b[tlen] = 0;
            tlen++;
            pos++;
        } else if (c == ',') {
            tr->tag[tlen] = TOK_COMMA;
            tr->a[tlen] = pos;
            tr->b[tlen] = 0;
            tlen++;
            pos++;
        } else if (c == '"') {
            int64_t start = pos + 1;
            int64_t j = start;
            int closed = 0;
            while (j < n) {
                uint8_t sc = buf[j];
                if (sc == '\\') {
                    escapes++;
                    j += 2;
                } else if (sc == '"') {
                    closed = 1;
                    break;
                } else {
                    j++;
                }
            }
            if (!closed) {
                ok = 0;
                break;
            }
            int64_t slen = j - start;
            tr->tag[tlen] = TOK_STR;
            tr->a[tlen] = start;
            tr->b[tlen] = slen;
            tlen++;
            strings++;
            str_bytes += slen;
            pos = j + 1;
        } else if (c == '-' || (c >= '0' && c <= '9')) {
            int neg = (c == '-');
            int64_t j = neg ? pos + 1 : pos;
            int64_t val = 0;
            int64_t digits = 0;
            while (j < n && buf[j] >= '0' && buf[j] <= '9') {
                val = val * 10 + (int64_t)(buf[j] - '0');
                digits++;
                j++;
            }
            if (digits == 0) {
                ok = 0;
                break;
            }
            int64_t sval = neg ? -val : val;
            tr->tag[tlen] = TOK_NUM;
            tr->a[tlen] = sval;
            tr->b[tlen] = j - pos;
            tlen++;
            numbers++;
            value_sum += sval;
            pos = j;
        } else if (c == 't' && pos + 3 < n && buf[pos + 1] == 'r'
                   && buf[pos + 2] == 'u' && buf[pos + 3] == 'e') {
            tr->tag[tlen] = TOK_TRUE;
            tr->a[tlen] = pos;
            tr->b[tlen] = 4;
            tlen++;
            bools++;
            pos += 4;
        } else if (c == 'f' && pos + 4 < n && buf[pos + 1] == 'a'
                   && buf[pos + 2] == 'l' && buf[pos + 3] == 's'
                   && buf[pos + 4] == 'e') {
            tr->tag[tlen] = TOK_FALSE;
            tr->a[tlen] = pos;
            tr->b[tlen] = 5;
            tlen++;
            bools++;
            pos += 5;
        } else if (c == 'n' && pos + 3 < n && buf[pos + 1] == 'u'
                   && buf[pos + 2] == 'l' && buf[pos + 3] == 'l') {
            tr->tag[tlen] = TOK_NULL;
            tr->a[tlen] = pos;
            tr->b[tlen] = 4;
            tlen++;
            nulls++;
            pos += 4;
        } else {
            ok = 0;
            break;
        }
    }

    tr->len = tlen;
    tr->objects = objects;
    tr->arrays = arrays;
    tr->numbers = numbers;
    tr->strings = strings;
    tr->bools = bools;
    tr->nulls = nulls;
    tr->escapes = escapes;
    tr->max_depth = max_depth;
    tr->value_sum = value_sum;
    tr->str_bytes = str_bytes;
    tr->ok = (ok && sp == 0 && depth == 0) ? 1 : 0;
}

static int eq5(const uint8_t *buf, int64_t off, int64_t n,
               uint8_t c0, uint8_t c1, uint8_t c2, uint8_t c3, uint8_t c4) {
    if (off < 0 || off + 5 > n) {
        return 0;
    }
    return buf[off] == c0 && buf[off + 1] == c1 && buf[off + 2] == c2
        && buf[off + 3] == c3 && buf[off + 4] == c4;
}

static QueryResult query_tape_dom(const uint8_t *buf, int64_t n, const TapeResult *tr) {
    QueryResult qr;
    qr.score_sum = 0;
    qr.delta_sum = 0;
    qr.score_cnt = 0;
    qr.link_ok = 1;
    qr.hash = hash64_init();

    for (int64_t i = 0; i < tr->len; i++) {
        int64_t tg = tr->tag[i];
        int64_t va = tr->a[i];
        int64_t vb = tr->b[i];
        if (tg == TOK_LBRACE || tg == TOK_LBRACK) {
            if (va <= i || va >= tr->len || tr->a[va] != i) {
                qr.link_ok = 0;
            }
        } else if (tg == TOK_STR && vb == 5 && i + 2 < tr->len
                   && tr->tag[i + 1] == TOK_COLON && tr->tag[i + 2] == TOK_NUM) {
            if (eq5(buf, va, n, 's', 'c', 'o', 'r', 'e')) {
                qr.score_sum += tr->a[i + 2];
                qr.score_cnt++;
            } else if (eq5(buf, va, n, 'd', 'e', 'l', 't', 'a')) {
                qr.delta_sum += tr->a[i + 2];
            }
        }
        int64_t mix = (tg * 131 + va * 17) ^ vb;
        qr.hash = fnv64_i32(qr.hash, mix);
    }
    qr.hash = fnv64_i32(qr.hash, qr.score_sum);
    qr.hash = fnv64_i32(qr.hash, qr.delta_sum);
    qr.hash = fnv64_i32(qr.hash, qr.score_cnt);
    return qr;
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    int64_t acc = 0;
    int ok = s[0] != '\0';
    for (size_t i = 0; s[i] != '\0' && ok; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && acc <= 1000000) {
            acc = acc * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000) ? acc : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t reps = DEFAULT_REPS * scale;
    ByteBuf doc = build_json_doc();
    int64_t n = (int64_t)doc.len;
    int64_t tape_cap = n / 2 + 1024;

    TapeResult tr;
    tr.tag = (int64_t *)calloc((size_t)tape_cap, sizeof(int64_t));
    tr.a = (int64_t *)calloc((size_t)tape_cap, sizeof(int64_t));
    tr.b = (int64_t *)calloc((size_t)tape_cap, sizeof(int64_t));
    tr.cap = tape_cap;
    int64_t stk[MAX_STACK];

    int64_t total_tokens = 0;
    int64_t total_objects = 0;
    int64_t total_arrays = 0;
    int64_t total_numbers = 0;
    int64_t total_strings = 0;
    int64_t total_bools = 0;
    int64_t total_nulls = 0;
    int64_t total_escapes = 0;
    int64_t max_depth = 0;
    int64_t total_value_sum = 0;
    int64_t total_score_sum = 0;
    int64_t total_delta_sum = 0;
    int64_t total_str_bytes = 0;
    int64_t ok_passes = 0;
    Hash64 agg = hash64_init();

    for (int64_t r = 0; r < reps; r++) {
        scan_json_tape(doc.data, n, &tr, stk);
        QueryResult qr = query_tape_dom(doc.data, n, &tr);
        if (tr.ok && qr.link_ok) {
            ok_passes++;
        }
        total_tokens += tr.len;
        total_objects += tr.objects;
        total_arrays += tr.arrays;
        total_numbers += tr.numbers;
        total_strings += tr.strings;
        total_bools += tr.bools;
        total_nulls += tr.nulls;
        total_escapes += tr.escapes;
        if (tr.max_depth > max_depth) {
            max_depth = tr.max_depth;
        }
        total_value_sum += tr.value_sum;
        total_score_sum += qr.score_sum;
        total_delta_sum += qr.delta_sum;
        total_str_bytes += tr.str_bytes;
        agg = fnv64_i32(agg, (int64_t)qr.hash.lo);
        agg = fnv64_i32(agg, (int64_t)qr.hash.hi);
    }

    printf("bench=w96_json_scan_dom reps=%lld doc_bytes=%lld total_bytes=%lld\n",
           (long long)reps, (long long)n, (long long)(n * reps));
    printf("counts tokens=%lld objects=%lld arrays=%lld numbers=%lld strings=%lld "
           "bools=%lld nulls=%lld escapes=%lld max_depth=%lld\n",
           (long long)total_tokens, (long long)total_objects, (long long)total_arrays,
           (long long)total_numbers, (long long)total_strings, (long long)total_bools,
           (long long)total_nulls, (long long)total_escapes, (long long)max_depth);
    printf("sums value_sum=%lld score_sum=%lld delta_sum=%lld str_bytes=%lld\n",
           (long long)total_value_sum, (long long)total_score_sum,
           (long long)total_delta_sum, (long long)total_str_bytes);
    printf("result ok=%lld/%lld fnv64=%08x%08x\n",
           (long long)ok_passes, (long long)reps, agg.hi, agg.lo);

    free(tr.tag);
    free(tr.a);
    free(tr.b);
    free(doc.data);
    return ok_passes == reps ? 0 : 1;
}
