/*
 * Delimiter-Based Multi-Range Field Extraction (`cut -d, -f1,3-5,8` & TSV/CSV
 * Variants) over Synthetic Datasets with Empty-Field Edge Cases (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_cut_fields_delim.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_CHUNKS = 96,
    CHUNK_LINES = 512,
    BUF_CAP = 65536,
    MAX_RANGES = 16,
    INF_FIELD = 1000000000,
    BYTE_TAB = 9,
    BYTE_NL = 10,
    BYTE_COMMA = 44,
    BYTE_DASH = 45,
    BYTE_ZERO = 48,
    BYTE_NINE = 57,
    BYTE_PIPE = 124,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 26544357
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t n_ranges;
    int64_t lo[MAX_RANGES];
    int64_t hi[MAX_RANGES];
} FieldSpec;

typedef struct {
    int64_t out_len;
    int64_t emitted_lines;
    int64_t suppressed_lines;
    int64_t passthrough_lines;
    int64_t extracted_fields;
    int64_t empty_fields;
} CutResult;

typedef struct {
    int64_t total_lines;
    int64_t emitted_lines;
    int64_t suppressed_lines;
    int64_t passthrough_lines;
    int64_t extracted_fields;
    int64_t empty_fields;
    int64_t in_bytes;
    int64_t out_bytes;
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

static U64 fnv_byte(U64 h, int64_t b) {
    uint64_t x = h.lo ^ ((uint64_t)b & 255ULL);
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

static int64_t token_char(int64_t idx) {
    if (idx < 26) {
        return 97 + idx;
    }
    if (idx < 36) {
        return 48 + (idx - 26);
    }
    return 95;
}

static FieldSpec parse_field_spec(const char *spec_str) {
    FieldSpec fs;
    memset(&fs, 0, sizeof(fs));
    int64_t raw_lo[MAX_RANGES];
    int64_t raw_hi[MAX_RANGES];
    int64_t n_raw = 0;

    int64_t slen = (int64_t)strlen(spec_str);
    int64_t pos = 0;
    while (pos < slen && n_raw < MAX_RANGES) {
        int64_t tok_end = pos;
        while (tok_end < slen && (int64_t)(unsigned char)spec_str[tok_end] != BYTE_COMMA) {
            tok_end++;
        }
        int64_t dash = -1;
        for (int64_t k = pos; k < tok_end; ++k) {
            if ((int64_t)(unsigned char)spec_str[k] == BYTE_DASH) {
                dash = k;
                break;
            }
        }
        int64_t lo = 0;
        int64_t hi = 0;
        if (dash < 0) {
            int64_t v = 0;
            for (int64_t k = pos; k < tok_end; ++k) {
                v = v * 10 + ((int64_t)(unsigned char)spec_str[k] - BYTE_ZERO);
            }
            lo = v;
            hi = v;
        } else {
            if (dash == pos) {
                lo = 1;
            } else {
                int64_t v = 0;
                for (int64_t k = pos; k < dash; ++k) {
                    v = v * 10 + ((int64_t)(unsigned char)spec_str[k] - BYTE_ZERO);
                }
                lo = v;
            }
            if (dash + 1 == tok_end) {
                hi = INF_FIELD;
            } else {
                int64_t v = 0;
                for (int64_t k = dash + 1; k < tok_end; ++k) {
                    v = v * 10 + ((int64_t)(unsigned char)spec_str[k] - BYTE_ZERO);
                }
                hi = v;
            }
        }
        if (lo >= 1 && hi >= lo) {
            raw_lo[n_raw] = lo;
            raw_hi[n_raw] = hi;
            n_raw++;
        }
        pos = tok_end + 1;
    }

    for (int64_t i = 1; i < n_raw; ++i) {
        int64_t klo = raw_lo[i];
        int64_t khi = raw_hi[i];
        int64_t j = i;
        while (j > 0 && (raw_lo[j - 1] > klo || (raw_lo[j - 1] == klo && raw_hi[j - 1] > khi))) {
            raw_lo[j] = raw_lo[j - 1];
            raw_hi[j] = raw_hi[j - 1];
            j--;
        }
        raw_lo[j] = klo;
        raw_hi[j] = khi;
    }

    int64_t nm = 0;
    for (int64_t i = 0; i < n_raw; ++i) {
        if (nm > 0 && raw_lo[i] <= fs.hi[nm - 1] + 1) {
            if (raw_hi[i] > fs.hi[nm - 1]) {
                fs.hi[nm - 1] = raw_hi[i];
            }
        } else {
            fs.lo[nm] = raw_lo[i];
            fs.hi[nm] = raw_hi[i];
            nm++;
        }
    }
    fs.n_ranges = nm;
    return fs;
}

static int64_t write_token(int64_t *buf, int64_t pos, int64_t *state, int64_t tlen) {
    int64_t s = *state;
    int64_t p = pos;
    for (int64_t c = 0; c < tlen; ++c) {
        s = lcg_next(s);
        if (p < BUF_CAP) {
            buf[p] = token_char((s >> 8) % 37);
            p++;
        }
    }
    *state = s;
    return p;
}

static int64_t gen_chunk(int64_t chunk_idx, int64_t delim, int64_t *buf) {
    int64_t s = lcg_next((SEED_BASE + chunk_idx * SEED_STRIDE) & M31);
    int64_t pos = 0;

    for (int64_t li = 0; li < CHUNK_LINES; ++li) {
        s = lcg_next(s);
        int64_t kind = (s >> 8) % 20;
        if (kind == 0) {
            /* Empty line */
        } else if (kind == 1 || kind == 2) {
            /* No-delimiter line */
            int64_t tlen = 3 + ((s >> 16) % 6);
            pos = write_token(buf, pos, &s, tlen);
        } else if (kind == 3) {
            /* All-empty fields */
            int64_t n_fields = 4 + ((s >> 16) % 7);
            for (int64_t f = 1; f < n_fields; ++f) {
                if (pos < BUF_CAP) {
                    buf[pos] = delim;
                    pos++;
                }
            }
        } else {
            int64_t n_fields = 0;
            if (kind == 4) {
                n_fields = 2 + ((s >> 16) % 3);
            } else if (kind == 5 || kind == 6) {
                n_fields = 6 + ((s >> 16) % 7);
            } else {
                n_fields = 5 + ((s >> 16) % 8);
            }
            for (int64_t f = 0; f < n_fields; ++f) {
                if (f > 0 && pos < BUF_CAP) {
                    buf[pos] = delim;
                    pos++;
                }
                int64_t force_empty = (kind == 5 || kind == 6) && (f == 0 || f == n_fields - 1);
                s = lcg_next(s);
                int64_t empty_roll = (s >> 8) % 100;
                int64_t empty_thresh = (kind == 5 || kind == 6) ? 35 : 25;
                if (!force_empty && empty_roll >= empty_thresh) {
                    int64_t tlen = 1 + ((s >> 16) % 7);
                    pos = write_token(buf, pos, &s, tlen);
                }
            }
        }
        if (pos < BUF_CAP) {
            buf[pos] = BYTE_NL;
            pos++;
        }
    }
    return pos;
}

static CutResult cut_buffer(
    const int64_t *in_buf,
    int64_t in_len,
    int64_t delim,
    int64_t out_delim,
    int64_t only_delimited,
    const FieldSpec *spec,
    int64_t *out_buf
) {
    CutResult res;
    memset(&res, 0, sizeof(res));

    int64_t pos = 0;
    int64_t out_pos = 0;
    while (pos < in_len) {
        int64_t line_end = pos;
        int64_t has_delim = 0;
        while (line_end < in_len && in_buf[line_end] != BYTE_NL) {
            if (in_buf[line_end] == delim) {
                has_delim = 1;
            }
            line_end++;
        }

        if (has_delim == 0) {
            if (only_delimited != 0) {
                res.suppressed_lines++;
            } else {
                for (int64_t k = pos; k < line_end; ++k) {
                    if (out_pos < BUF_CAP) {
                        out_buf[out_pos] = in_buf[k];
                        out_pos++;
                    }
                }
                if (out_pos < BUF_CAP) {
                    out_buf[out_pos] = BYTE_NL;
                    out_pos++;
                }
                res.emitted_lines++;
                res.passthrough_lines++;
            }
        } else {
            int64_t f_start = pos;
            int64_t field_idx = 1;
            int64_t r_idx = 0;
            int64_t emitted_in_line = 0;
            int64_t done = 0;
            while (done == 0) {
                int64_t f_end = f_start;
                while (f_end < line_end && in_buf[f_end] != delim) {
                    f_end++;
                }
                while (r_idx < spec->n_ranges && spec->hi[r_idx] < field_idx) {
                    r_idx++;
                }
                int64_t selected = (r_idx < spec->n_ranges && field_idx >= spec->lo[r_idx] &&
                                    field_idx <= spec->hi[r_idx])
                                       ? 1
                                       : 0;
                if (selected != 0) {
                    if (emitted_in_line > 0 && out_pos < BUF_CAP) {
                        out_buf[out_pos] = out_delim;
                        out_pos++;
                    }
                    for (int64_t k = f_start; k < f_end; ++k) {
                        if (out_pos < BUF_CAP) {
                            out_buf[out_pos] = in_buf[k];
                            out_pos++;
                        }
                    }
                    res.extracted_fields++;
                    if (f_start == f_end) {
                        res.empty_fields++;
                    }
                    emitted_in_line++;
                }
                if (f_end == line_end) {
                    done = 1;
                } else {
                    f_start = f_end + 1;
                    field_idx++;
                }
            }
            if (out_pos < BUF_CAP) {
                out_buf[out_pos] = BYTE_NL;
                out_pos++;
            }
            res.emitted_lines++;
        }

        pos = (line_end < in_len) ? (line_end + 1) : in_len;
    }

    res.out_len = out_pos;
    return res;
}

static void run_chunk(
    int64_t chunk_idx,
    const FieldSpec *specs,
    const int64_t *expected_ranges,
    int64_t *in_buf,
    int64_t *out_buf,
    BenchSummary *sum
) {
    int64_t prof = chunk_idx % 4;
    int64_t delim = (prof < 2) ? BYTE_COMMA : BYTE_TAB;
    int64_t out_delim = (prof < 2 || prof == 3) ? BYTE_COMMA : BYTE_PIPE;
    int64_t only_delimited = (prof == 1 || prof == 3) ? 1 : 0;
    const FieldSpec *spec = &specs[prof];

    int64_t in_len = gen_chunk(chunk_idx, delim, in_buf);
    CutResult res = cut_buffer(in_buf, in_len, delim, out_delim, only_delimited, spec, out_buf);

    int64_t nl_count = 0;
    U64 h = sum->h;
    for (int64_t i = 0; i < res.out_len; ++i) {
        if (out_buf[i] == BYTE_NL) {
            nl_count++;
        }
        h = fnv_byte(h, out_buf[i]);
    }
    h = fnv_i64(h, res.out_len);
    h = fnv_i64(h, res.emitted_lines);
    h = fnv_i64(h, res.suppressed_lines);
    h = fnv_i64(h, res.extracted_fields);
    h = fnv_i64(h, res.empty_fields);

    int64_t err = 0;
    if (spec->n_ranges != expected_ranges[prof]) {
        err++;
    }
    if (nl_count != res.emitted_lines) {
        err++;
    }
    if (res.emitted_lines + res.suppressed_lines != CHUNK_LINES) {
        err++;
    }
    if (only_delimited != 0 && res.passthrough_lines != 0) {
        err++;
    }

    sum->total_lines += CHUNK_LINES;
    sum->emitted_lines += res.emitted_lines;
    sum->suppressed_lines += res.suppressed_lines;
    sum->passthrough_lines += res.passthrough_lines;
    sum->extracted_fields += res.extracted_fields;
    sum->empty_fields += res.empty_fields;
    sum->in_bytes += in_len;
    sum->out_bytes += res.out_len;
    sum->verify_err += err;
    sum->h = h;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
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
    int64_t total_chunks = (int64_t)BASE_CHUNKS * scale;

    FieldSpec specs[4];
    specs[0] = parse_field_spec("1,3-5,8");
    specs[1] = parse_field_spec("1,3-5,8");
    specs[2] = parse_field_spec("2-4,4-6,1,9-");
    specs[3] = parse_field_spec("-2,5,7-8,12");
    int64_t expected_ranges[4] = {3, 3, 2, 4};

    int64_t *in_buf = (int64_t *)calloc((size_t)BUF_CAP, sizeof(int64_t));
    int64_t *out_buf = (int64_t *)calloc((size_t)BUF_CAP, sizeof(int64_t));
    if (in_buf == NULL || out_buf == NULL) {
        free(in_buf);
        free(out_buf);
        return 1;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t c = 0; c < total_chunks; ++c) {
        run_chunk(c, specs, expected_ranges, in_buf, out_buf, &sum);
    }

    free(in_buf);
    free(out_buf);

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_chunks);
    hf = fnv_i64(hf, sum.total_lines);
    hf = fnv_i64(hf, sum.emitted_lines);
    hf = fnv_i64(hf, sum.suppressed_lines);
    hf = fnv_i64(hf, sum.passthrough_lines);
    hf = fnv_i64(hf, sum.extracted_fields);
    hf = fnv_i64(hf, sum.empty_fields);
    hf = fnv_i64(hf, sum.in_bytes);
    hf = fnv_i64(hf, sum.out_bytes);

    int64_t ok = (sum.verify_err == 0 && sum.emitted_lines > 0 && sum.suppressed_lines > 0 &&
                  sum.passthrough_lines > 0 && sum.extracted_fields > 0 && sum.empty_fields > 0 &&
                  sum.emitted_lines + sum.suppressed_lines == sum.total_lines)
                     ? 1
                     : 0;

    printf(
        "coreutils_cut_fields_delim scale=%" PRId64 " chunks=%" PRId64
        " lines=%" PRId64 " emitted=%" PRId64 " suppressed=%" PRId64
        " passthrough=%" PRId64 " fields=%" PRId64 " empty_fields=%" PRId64
        " in_bytes=%" PRId64 " out_bytes=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_chunks,
        sum.total_lines,
        sum.emitted_lines,
        sum.suppressed_lines,
        sum.passthrough_lines,
        sum.extracted_fields,
        sum.empty_fields,
        sum.in_bytes,
        sum.out_bytes,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
