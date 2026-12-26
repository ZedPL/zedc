/*
 * Deterministic `sed`-Style Stream Line-Range Editor and Multi-Pattern
 * Literal/Anchored Substitution Engine (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_sed_stream_sub.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_CHUNKS = 80,
    CHUNK_LINES = 512,
    BUF_CAP = 65536,
    LINE_CAP = 256,
    PAT_CAP = 16,
    MAX_RULES = 6,
    INF_LINE = 1000000000,
    BYTE_NL = 10,
    BYTE_SPACE = 32,
    BYTE_HASH = 35,
    BYTE_COLON = 58,
    BYTE_EQ = 61,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 314159265,
    SEED_STRIDE = 26544357,

    CMD_SUB = 1,
    CMD_DELETE = 2,
    CMD_TRANS = 3,
    CMD_APPEND = 4,

    ADDR_ALL = 0,
    ADDR_RANGE = 1,
    ADDR_STEP = 2,

    ANCHOR_NONE = 0,
    ANCHOR_START = 1,
    ANCHOR_END = 2,

    FLAG_GLOBAL = 1,
    FLAG_ICASE = 2,
    FLAG_PRINT = 4
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t cmd;
    int64_t addr_kind;
    int64_t addr_lo;
    int64_t addr_hi;
    int64_t addr_step;
    int64_t negate;
    int64_t anchor;
    int64_t flags;
    int64_t pat_len;
    int64_t repl_len;
    int64_t pat[PAT_CAP];
    int64_t repl[PAT_CAP];
} SedRule;

typedef struct {
    int64_t quiet;
    int64_t n_rules;
    SedRule rules[MAX_RULES];
} SedScript;

typedef struct {
    int64_t out_len;
    int64_t emitted_lines;
    int64_t deleted_lines;
    int64_t sub_count;
    int64_t trans_count;
    int64_t append_count;
} ChunkRes;

typedef struct {
    int64_t total_lines;
    int64_t emitted_lines;
    int64_t deleted_lines;
    int64_t sub_count;
    int64_t trans_count;
    int64_t append_count;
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

static int64_t ascii_lower(int64_t b) {
    if (b >= 65 && b <= 90) {
        return b + 32;
    }
    return b;
}

static SedRule make_rule(
    int64_t cmd,
    int64_t addr_kind,
    int64_t addr_lo,
    int64_t addr_hi,
    int64_t addr_step,
    int64_t negate,
    int64_t anchor,
    int64_t flags,
    const char *pat_s,
    const char *repl_s
) {
    SedRule r;
    memset(&r, 0, sizeof(r));
    r.cmd = cmd;
    r.addr_kind = addr_kind;
    r.addr_lo = addr_lo;
    r.addr_hi = addr_hi;
    r.addr_step = addr_step;
    r.negate = negate;
    r.anchor = anchor;
    r.flags = flags;
    int64_t plen = (int64_t)strlen(pat_s);
    if (plen > PAT_CAP) {
        plen = PAT_CAP;
    }
    r.pat_len = plen;
    for (int64_t i = 0; i < plen; ++i) {
        r.pat[i] = (int64_t)(unsigned char)pat_s[i];
    }
    int64_t rlen = (int64_t)strlen(repl_s);
    if (rlen > PAT_CAP) {
        rlen = PAT_CAP;
    }
    r.repl_len = rlen;
    for (int64_t i = 0; i < rlen; ++i) {
        r.repl[i] = (int64_t)(unsigned char)repl_s[i];
    }
    return r;
}

static SedScript build_script(int64_t prof) {
    SedScript sc;
    memset(&sc, 0, sizeof(sc));
    if (prof == 0) {
        sc.quiet = 0;
        sc.n_rules = 4;
        sc.rules[0] = make_rule(CMD_DELETE, ADDR_ALL, 1, INF_LINE, 1, 0, ANCHOR_START, 0, "#", "");
        sc.rules[1] = make_rule(
            CMD_SUB, ADDR_RANGE, 1, 400, 1, 0, ANCHOR_NONE, FLAG_GLOBAL, "foo", "QUX"
        );
        sc.rules[2] = make_rule(
            CMD_SUB, ADDR_RANGE, 50, 480, 1, 0, ANCHOR_START, FLAG_ICASE, "WARN:", "ALERT:"
        );
        sc.rules[3] = make_rule(
            CMD_SUB, ADDR_STEP, 1, INF_LINE, 4, 0, ANCHOR_END, 0, ".bak", ".old"
        );
    } else if (prof == 1) {
        sc.quiet = 1;
        sc.n_rules = 3;
        sc.rules[0] = make_rule(
            CMD_SUB,
            ADDR_ALL,
            1,
            INF_LINE,
            1,
            0,
            ANCHOR_NONE,
            FLAG_GLOBAL | FLAG_PRINT,
            "ERROR",
            "CRITICAL"
        );
        sc.rules[1] = make_rule(
            CMD_SUB,
            ADDR_RANGE,
            20,
            450,
            1,
            0,
            ANCHOR_NONE,
            FLAG_ICASE | FLAG_PRINT,
            "legacy",
            "modern"
        );
        sc.rules[2] = make_rule(
            CMD_SUB,
            ADDR_STEP,
            2,
            INF_LINE,
            5,
            0,
            ANCHOR_NONE,
            FLAG_GLOBAL | FLAG_PRINT,
            "v1",
            "v2"
        );
    } else if (prof == 2) {
        sc.quiet = 0;
        sc.n_rules = 5;
        sc.rules[0] = make_rule(CMD_DELETE, ADDR_RANGE, 100, 200, 1, 0, ANCHOR_NONE, 0, "", "");
        sc.rules[1] = make_rule(
            CMD_SUB, ADDR_ALL, 1, INF_LINE, 1, 0, ANCHOR_NONE, FLAG_GLOBAL, "http:", "https:"
        );
        sc.rules[2] = make_rule(
            CMD_SUB, ADDR_ALL, 1, INF_LINE, 1, 0, ANCHOR_NONE, FLAG_GLOBAL, "tmp", "var_tmp"
        );
        sc.rules[3] = make_rule(
            CMD_TRANS, ADDR_STEP, 3, INF_LINE, 7, 0, ANCHOR_NONE, 0, "aeiou", "AEIOU"
        );
        sc.rules[4] = make_rule(
            CMD_SUB, ADDR_RANGE, 1, 80, 1, 0, ANCHOR_END, 0, "END", "DONE"
        );
    } else {
        sc.quiet = 0;
        sc.n_rules = 4;
        sc.rules[0] = make_rule(
            CMD_SUB, ADDR_RANGE, 1, 120, 1, 1, ANCHOR_NONE, FLAG_GLOBAL, "bar", "B"
        );
        sc.rules[1] = make_rule(
            CMD_SUB, ADDR_ALL, 1, INF_LINE, 1, 0, ANCHOR_START, FLAG_ICASE, "DEBUG:", "DBG:"
        );
        sc.rules[2] = make_rule(
            CMD_SUB, ADDR_ALL, 1, INF_LINE, 1, 0, ANCHOR_NONE, FLAG_GLOBAL, "baz", "BAZ_OK"
        );
        sc.rules[3] = make_rule(
            CMD_APPEND, ADDR_STEP, 1, INF_LINE, 16, 0, ANCHOR_NONE, 0, "", "---SYNC---"
        );
    }
    return sc;
}

static int64_t write_lit(int64_t *buf, int64_t pos, const char *lit) {
    int64_t n = (int64_t)strlen(lit);
    int64_t p = pos;
    for (int64_t i = 0; i < n; ++i) {
        if (p < BUF_CAP) {
            buf[p] = (int64_t)(unsigned char)lit[i];
            p++;
        }
    }
    return p;
}

static int64_t write_word_by_id(int64_t *buf, int64_t pos, int64_t wid) {
    if (wid == 0) {
        return write_lit(buf, pos, "foo");
    }
    if (wid == 1) {
        return write_lit(buf, pos, "bar");
    }
    if (wid == 2) {
        return write_lit(buf, pos, "baz");
    }
    if (wid == 3) {
        return write_lit(buf, pos, "tmp");
    }
    if (wid == 4) {
        return write_lit(buf, pos, "legacy");
    }
    if (wid == 5) {
        return write_lit(buf, pos, "LEGACY");
    }
    if (wid == 6) {
        return write_lit(buf, pos, "http://node");
    }
    if (wid == 7) {
        return write_lit(buf, pos, "ERROR");
    }
    if (wid == 8) {
        return write_lit(buf, pos, "v1");
    }
    if (wid == 9) {
        return write_lit(buf, pos, "alpha");
    }
    if (wid == 10) {
        return write_lit(buf, pos, "beta");
    }
    if (wid == 11) {
        return write_lit(buf, pos, "omega");
    }
    return write_lit(buf, pos, "item");
}

static int64_t gen_chunk(int64_t chunk_idx, int64_t *buf) {
    int64_t s = lcg_next((SEED_BASE + chunk_idx * SEED_STRIDE) & M31);
    int64_t pos = 0;

    for (int64_t li = 0; li < CHUNK_LINES; ++li) {
        s = lcg_next(s);
        int64_t pkind = (s >> 8) % 10;
        if (pkind == 0) {
            pos = write_lit(buf, pos, "# ");
        } else if (pkind == 1) {
            pos = write_lit(buf, pos, "WARN: ");
        } else if (pkind == 2) {
            pos = write_lit(buf, pos, "warn: ");
        } else if (pkind == 3) {
            pos = write_lit(buf, pos, "DEBUG: ");
        } else if (pkind == 4) {
            pos = write_lit(buf, pos, "debug: ");
        } else if (pkind == 5) {
            pos = write_lit(buf, pos, "INFO: ");
        } else {
            pos = write_lit(buf, pos, "cfg=");
        }

        s = lcg_next(s);
        int64_t n_toks = 4 + ((s >> 8) % 5);
        for (int64_t t = 0; t < n_toks; ++t) {
            if (t > 0 && pos < BUF_CAP) {
                buf[pos] = BYTE_SPACE;
                pos++;
            }
            s = lcg_next(s);
            int64_t wid = (s >> 8) % 13;
            pos = write_word_by_id(buf, pos, wid);
        }

        s = lcg_next(s);
        int64_t skind = (s >> 8) % 8;
        if (skind == 0) {
            pos = write_lit(buf, pos, ".bak");
        } else if (skind == 1) {
            pos = write_lit(buf, pos, " END");
        } else if (skind == 2) {
            pos = write_lit(buf, pos, "_v1");
        }

        if (pos < BUF_CAP) {
            buf[pos] = BYTE_NL;
            pos++;
        }
    }
    return pos;
}

static int64_t addr_matches(const SedRule *r, int64_t line_no) {
    int64_t m = 0;
    if (r->addr_kind == ADDR_ALL) {
        m = 1;
    } else if (r->addr_kind == ADDR_RANGE) {
        m = (line_no >= r->addr_lo && line_no <= r->addr_hi) ? 1 : 0;
    } else {
        m = (line_no >= r->addr_lo && ((line_no - r->addr_lo) % r->addr_step) == 0) ? 1 : 0;
    }
    if (r->negate != 0) {
        return m == 0 ? 1 : 0;
    }
    return m;
}

static int64_t match_at(
    const int64_t *line,
    int64_t len,
    int64_t pos,
    const SedRule *r,
    int64_t icase
) {
    if (r->pat_len <= 0 || pos < 0 || pos + r->pat_len > len) {
        return 0;
    }
    for (int64_t k = 0; k < r->pat_len; ++k) {
        int64_t lb = line[pos + k];
        int64_t pb = r->pat[k];
        if (icase != 0) {
            if (ascii_lower(lb) != ascii_lower(pb)) {
                return 0;
            }
        } else if (lb != pb) {
            return 0;
        }
    }
    return 1;
}

static int64_t line_matches_pat(const int64_t *line, int64_t len, const SedRule *r) {
    if (r->pat_len == 0) {
        return 1;
    }
    int64_t icase = (r->flags & FLAG_ICASE) != 0 ? 1 : 0;
    if (r->anchor == ANCHOR_START) {
        return match_at(line, len, 0, r, icase);
    }
    if (r->anchor == ANCHOR_END) {
        return match_at(line, len, len - r->pat_len, r, icase);
    }
    for (int64_t p = 0; p + r->pat_len <= len; ++p) {
        if (match_at(line, len, p, r, icase) != 0) {
            return 1;
        }
    }
    return 0;
}

static int64_t apply_sub(
    const int64_t *src,
    int64_t src_len,
    const SedRule *r,
    int64_t *dst,
    int64_t *out_subs
) {
    int64_t icase = (r->flags & FLAG_ICASE) != 0 ? 1 : 0;
    int64_t is_global = (r->flags & FLAG_GLOBAL) != 0 ? 1 : 0;
    int64_t subs = 0;
    int64_t dpos = 0;

    if (r->anchor == ANCHOR_START) {
        if (match_at(src, src_len, 0, r, icase) != 0) {
            for (int64_t k = 0; k < r->repl_len; ++k) {
                if (dpos < LINE_CAP) {
                    dst[dpos] = r->repl[k];
                    dpos++;
                }
            }
            for (int64_t k = r->pat_len; k < src_len; ++k) {
                if (dpos < LINE_CAP) {
                    dst[dpos] = src[k];
                    dpos++;
                }
            }
            subs = 1;
        } else {
            for (int64_t k = 0; k < src_len; ++k) {
                dst[k] = src[k];
            }
            dpos = src_len;
        }
        *out_subs = subs;
        return dpos;
    }

    if (r->anchor == ANCHOR_END) {
        int64_t start = src_len - r->pat_len;
        if (match_at(src, src_len, start, r, icase) != 0) {
            for (int64_t k = 0; k < start; ++k) {
                if (dpos < LINE_CAP) {
                    dst[dpos] = src[k];
                    dpos++;
                }
            }
            for (int64_t k = 0; k < r->repl_len; ++k) {
                if (dpos < LINE_CAP) {
                    dst[dpos] = r->repl[k];
                    dpos++;
                }
            }
            subs = 1;
        } else {
            for (int64_t k = 0; k < src_len; ++k) {
                dst[k] = src[k];
            }
            dpos = src_len;
        }
        *out_subs = subs;
        return dpos;
    }

    int64_t pos = 0;
    while (pos < src_len) {
        int64_t can_sub = (is_global != 0 || subs == 0) ? 1 : 0;
        if (can_sub != 0 && match_at(src, src_len, pos, r, icase) != 0) {
            for (int64_t k = 0; k < r->repl_len; ++k) {
                if (dpos < LINE_CAP) {
                    dst[dpos] = r->repl[k];
                    dpos++;
                }
            }
            pos += r->pat_len;
            subs++;
        } else {
            if (dpos < LINE_CAP) {
                dst[dpos] = src[pos];
                dpos++;
            }
            pos++;
        }
    }
    *out_subs = subs;
    return dpos;
}

static int64_t apply_trans(int64_t *line, int64_t len, const SedRule *r) {
    int64_t changed = 0;
    int64_t mlen = r->pat_len < r->repl_len ? r->pat_len : r->repl_len;
    for (int64_t i = 0; i < len; ++i) {
        int64_t b = line[i];
        for (int64_t k = 0; k < mlen; ++k) {
            if (b == r->pat[k]) {
                line[i] = r->repl[k];
                changed++;
                break;
            }
        }
    }
    return changed;
}

static int64_t emit_line(int64_t *out_buf, int64_t out_pos, const int64_t *line, int64_t len) {
    int64_t p = out_pos;
    for (int64_t i = 0; i < len; ++i) {
        if (p < BUF_CAP) {
            out_buf[p] = line[i];
            p++;
        }
    }
    if (p < BUF_CAP) {
        out_buf[p] = BYTE_NL;
        p++;
    }
    return p;
}

static ChunkRes run_sed_buffer(
    const int64_t *in_buf,
    int64_t in_len,
    const SedScript *sc,
    int64_t *out_buf,
    int64_t *cur_line,
    int64_t *nxt_line
) {
    ChunkRes res;
    memset(&res, 0, sizeof(res));

    int64_t pos = 0;
    int64_t out_pos = 0;
    int64_t line_no = 1;

    while (pos < in_len) {
        int64_t line_end = pos;
        while (line_end < in_len && in_buf[line_end] != BYTE_NL) {
            line_end++;
        }
        int64_t cur_len = line_end - pos;
        if (cur_len > LINE_CAP) {
            cur_len = LINE_CAP;
        }
        for (int64_t k = 0; k < cur_len; ++k) {
            cur_line[k] = in_buf[pos + k];
        }

        int64_t deleted = 0;
        int64_t append_rule = -1;

        for (int64_t ri = 0; ri < sc->n_rules && deleted == 0; ++ri) {
            const SedRule *r = &sc->rules[ri];
            if (addr_matches(r, line_no) == 0) {
                continue;
            }
            if (r->cmd == CMD_DELETE) {
                if (line_matches_pat(cur_line, cur_len, r) != 0) {
                    deleted = 1;
                    res.deleted_lines++;
                }
            } else if (r->cmd == CMD_SUB) {
                int64_t subs = 0;
                int64_t nlen = apply_sub(cur_line, cur_len, r, nxt_line, &subs);
                if (subs > 0) {
                    for (int64_t k = 0; k < nlen; ++k) {
                        cur_line[k] = nxt_line[k];
                    }
                    cur_len = nlen;
                    res.sub_count += subs;
                    if ((r->flags & FLAG_PRINT) != 0) {
                        out_pos = emit_line(out_buf, out_pos, cur_line, cur_len);
                        res.emitted_lines++;
                    }
                }
            } else if (r->cmd == CMD_TRANS) {
                int64_t tc = apply_trans(cur_line, cur_len, r);
                res.trans_count += tc;
            } else if (r->cmd == CMD_APPEND) {
                append_rule = ri;
            }
        }

        if (deleted == 0) {
            if (sc->quiet == 0) {
                out_pos = emit_line(out_buf, out_pos, cur_line, cur_len);
                res.emitted_lines++;
            }
            if (append_rule >= 0) {
                const SedRule *ar = &sc->rules[append_rule];
                out_pos = emit_line(out_buf, out_pos, ar->repl, ar->repl_len);
                res.emitted_lines++;
                res.append_count++;
            }
        }

        pos = (line_end < in_len) ? (line_end + 1) : in_len;
        line_no++;
    }

    res.out_len = out_pos;
    return res;
}

static void run_chunk(
    int64_t chunk_idx,
    const SedScript *scripts,
    int64_t *in_buf,
    int64_t *out_buf,
    int64_t *cur_line,
    int64_t *nxt_line,
    BenchSummary *sum
) {
    int64_t prof = chunk_idx % 4;
    const SedScript *sc = &scripts[prof];
    int64_t in_len = gen_chunk(chunk_idx, in_buf);
    ChunkRes res = run_sed_buffer(in_buf, in_len, sc, out_buf, cur_line, nxt_line);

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
    h = fnv_i64(h, res.deleted_lines);
    h = fnv_i64(h, res.sub_count);
    h = fnv_i64(h, res.trans_count);
    h = fnv_i64(h, res.append_count);

    int64_t err = 0;
    if (nl_count != res.emitted_lines) {
        err++;
    }
    if (sc->quiet == 0 && res.emitted_lines != CHUNK_LINES - res.deleted_lines + res.append_count) {
        err++;
    }

    sum->total_lines += CHUNK_LINES;
    sum->emitted_lines += res.emitted_lines;
    sum->deleted_lines += res.deleted_lines;
    sum->sub_count += res.sub_count;
    sum->trans_count += res.trans_count;
    sum->append_count += res.append_count;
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

    SedScript scripts[4];
    for (int64_t p = 0; p < 4; ++p) {
        scripts[p] = build_script(p);
    }

    int64_t *in_buf = (int64_t *)calloc((size_t)BUF_CAP, sizeof(int64_t));
    int64_t *out_buf = (int64_t *)calloc((size_t)BUF_CAP, sizeof(int64_t));
    int64_t *cur_line = (int64_t *)calloc((size_t)LINE_CAP, sizeof(int64_t));
    int64_t *nxt_line = (int64_t *)calloc((size_t)LINE_CAP, sizeof(int64_t));
    if (in_buf == NULL || out_buf == NULL || cur_line == NULL || nxt_line == NULL) {
        free(in_buf);
        free(out_buf);
        free(cur_line);
        free(nxt_line);
        return 1;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t c = 0; c < total_chunks; ++c) {
        run_chunk(c, scripts, in_buf, out_buf, cur_line, nxt_line, &sum);
    }

    free(in_buf);
    free(out_buf);
    free(cur_line);
    free(nxt_line);

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_chunks);
    hf = fnv_i64(hf, sum.total_lines);
    hf = fnv_i64(hf, sum.emitted_lines);
    hf = fnv_i64(hf, sum.deleted_lines);
    hf = fnv_i64(hf, sum.sub_count);
    hf = fnv_i64(hf, sum.trans_count);
    hf = fnv_i64(hf, sum.append_count);
    hf = fnv_i64(hf, sum.in_bytes);
    hf = fnv_i64(hf, sum.out_bytes);

    int64_t ok = (sum.verify_err == 0 && sum.emitted_lines > 0 && sum.deleted_lines > 0 &&
                  sum.sub_count > 0 && sum.trans_count > 0 && sum.append_count > 0)
                     ? 1
                     : 0;

    printf(
        "coreutils_sed_stream_sub scale=%" PRId64 " chunks=%" PRId64 " lines=%" PRId64
        " emitted=%" PRId64 " deleted=%" PRId64 " subs=%" PRId64 " trans=%" PRId64
        " appended=%" PRId64 " in_bytes=%" PRId64 " out_bytes=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_chunks,
        sum.total_lines,
        sum.emitted_lines,
        sum.deleted_lines,
        sum.sub_count,
        sum.trans_count,
        sum.append_count,
        sum.in_bytes,
        sum.out_bytes,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
