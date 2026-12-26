/*
 * Coreutils `diff` Myers O(ND) Shortest Edit Script & Unified Diff Hunk
 * Checksum Generator over Synthetic Text Lines (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_diff_myers_ses.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_PAIRS = 48,
    BASE_LINES = 640,
    CTX_LINES = 3,
    OP_EQ = 0,
    OP_DEL = 1,
    OP_INS = 2,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 314159265,
    SEED_STRIDE = 27182819
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t *buf;
    int64_t buf_len;
    int64_t buf_cap;
    int64_t *offs;
    int64_t offs_len;
    int64_t offs_cap;
    int64_t *hashes;
    int64_t hash_cap;
    int64_t n_lines;
} LineDoc;

typedef struct {
    int64_t *ops;
    int64_t op_len;
    int64_t ses_d;
    int64_t snake_steps;
} MyersRes;

typedef struct {
    int64_t hunks;
    int64_t udiff_bytes;
    int64_t eq_lines;
    int64_t del_lines;
    int64_t ins_lines;
    int64_t ctx_lines;
    U64 h_udiff;
} UdiffRes;

typedef struct {
    int64_t total_a_lines;
    int64_t total_b_lines;
    int64_t total_ses_d;
    int64_t max_ses_d;
    int64_t total_snakes;
    int64_t total_hunks;
    int64_t eq_lines;
    int64_t del_lines;
    int64_t ins_lines;
    int64_t ctx_lines;
    int64_t udiff_bytes;
    int64_t verify_err;
    U64 h_udiff;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_byte(U64 h, int64_t b) {
    uint64_t x = h.lo ^ (uint64_t)(b & 255);
    uint64_t prod = x * 435ULL;
    uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
    U64 out;
    out.hi = nh;
    out.lo = prod & M32;
    return out;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    U64 c = h;
    for (int k = 0; k < 8; ++k) {
        c = fnv_byte(c, (int64_t)((uv >> (k * 8)) & 255ULL));
    }
    return c;
}

static U64 fnv_u64(U64 h, U64 v) {
    return fnv_i64(fnv_i64(h, (int64_t)v.hi), (int64_t)v.lo);
}

static U64 fnv_dec(U64 h, int64_t v, int64_t *bytes_out) {
    if (v == 0) {
        *bytes_out += 1;
        return fnv_byte(h, 48);
    }
    int64_t digits[24];
    int64_t nd = 0;
    int64_t cur = v;
    while (cur > 0) {
        digits[nd++] = 48 + (cur % 10);
        cur /= 10;
    }
    U64 c = h;
    for (int64_t i = nd - 1; i >= 0; --i) {
        c = fnv_byte(c, digits[i]);
    }
    *bytes_out += nd;
    return c;
}

static U64 fnv_slice(U64 h, const int64_t *buf, int64_t s, int64_t e) {
    U64 c = h;
    for (int64_t p = s; p < e; ++p) {
        c = fnv_byte(c, buf[p]);
    }
    return c;
}

static void doc_init(LineDoc *doc, int64_t est_lines) {
    doc->buf_len = 0;
    doc->buf_cap = est_lines * 40 + 64;
    doc->buf = (int64_t *)malloc((size_t)doc->buf_cap * sizeof(int64_t));
    doc->offs_len = 1;
    doc->offs_cap = est_lines + 16;
    doc->offs = (int64_t *)malloc((size_t)doc->offs_cap * sizeof(int64_t));
    doc->hash_cap = est_lines + 16;
    doc->hashes = (int64_t *)malloc((size_t)doc->hash_cap * sizeof(int64_t));
    if (!doc->buf || !doc->offs || !doc->hashes) {
        fprintf(stderr, "oom\n");
        exit(2);
    }
    doc->offs[0] = 0;
    doc->n_lines = 0;
}

static void doc_free(LineDoc *doc) {
    free(doc->buf);
    free(doc->offs);
    free(doc->hashes);
    doc->buf = NULL;
    doc->offs = NULL;
    doc->hashes = NULL;
}

static void doc_append_line(LineDoc *doc, const int64_t *line, int64_t len) {
    if (doc->buf_len + len > doc->buf_cap) {
        while (doc->buf_len + len > doc->buf_cap) {
            doc->buf_cap *= 2;
        }
        doc->buf = (int64_t *)realloc(doc->buf, (size_t)doc->buf_cap * sizeof(int64_t));
        if (!doc->buf) {
            fprintf(stderr, "oom\n");
            exit(2);
        }
    }
    int64_t lh = 2166136261LL & (int64_t)M31;
    for (int64_t i = 0; i < len; ++i) {
        int64_t b = line[i];
        doc->buf[doc->buf_len++] = b;
        lh = ((lh ^ b) * 16777619LL) & (int64_t)M31;
    }
    if (doc->offs_len + 1 > doc->offs_cap) {
        doc->offs_cap *= 2;
        doc->offs = (int64_t *)realloc(doc->offs, (size_t)doc->offs_cap * sizeof(int64_t));
        if (!doc->offs) {
            fprintf(stderr, "oom\n");
            exit(2);
        }
    }
    if (doc->n_lines + 1 > doc->hash_cap) {
        doc->hash_cap *= 2;
        doc->hashes = (int64_t *)realloc(doc->hashes, (size_t)doc->hash_cap * sizeof(int64_t));
        if (!doc->hashes) {
            fprintf(stderr, "oom\n");
            exit(2);
        }
    }
    doc->offs[doc->offs_len++] = doc->buf_len;
    doc->hashes[doc->n_lines] = lh;
    doc->n_lines += 1;
}

static int64_t format_line(int64_t *out, int64_t kind, int64_t id, int64_t tok) {
    int64_t n = 0;
    if (kind == 0) {
        /* "fn p_" + 4d + "(a_" + 2d + ",b_" + 2d + ") {" */
        out[n++] = 102; out[n++] = 110; out[n++] = 32; out[n++] = 112; out[n++] = 95;
        out[n++] = 48 + (id / 1000) % 10;
        out[n++] = 48 + (id / 100) % 10;
        out[n++] = 48 + (id / 10) % 10;
        out[n++] = 48 + id % 10;
        out[n++] = 40; out[n++] = 97; out[n++] = 95;
        out[n++] = 48 + (tok / 10) % 10;
        out[n++] = 48 + tok % 10;
        out[n++] = 44; out[n++] = 98; out[n++] = 95;
        out[n++] = 48 + ((tok / 100) / 10) % 10;
        out[n++] = 48 + (tok / 100) % 10;
        out[n++] = 41; out[n++] = 32; out[n++] = 123;
    } else if (kind == 1) {
        /* "  v_" + 3d + " = s_" + 2d + " + " + 5d + ";" */
        out[n++] = 32; out[n++] = 32; out[n++] = 118; out[n++] = 95;
        out[n++] = 48 + (id / 100) % 10;
        out[n++] = 48 + (id / 10) % 10;
        out[n++] = 48 + id % 10;
        out[n++] = 32; out[n++] = 61; out[n++] = 32; out[n++] = 115; out[n++] = 95;
        out[n++] = 48 + (tok / 10) % 10;
        out[n++] = 48 + tok % 10;
        out[n++] = 32; out[n++] = 43; out[n++] = 32;
        out[n++] = 48 + (tok / 10000) % 10;
        out[n++] = 48 + (tok / 1000) % 10;
        out[n++] = 48 + (tok / 100) % 10;
        out[n++] = 48 + (tok / 10) % 10;
        out[n++] = 48 + tok % 10;
        out[n++] = 59;
    } else if (kind == 2) {
        /* "  if (f_" + 2d + " == " + 2d + ") { go(" + 3d + "); }" */
        out[n++] = 32; out[n++] = 32; out[n++] = 105; out[n++] = 102; out[n++] = 32;
        out[n++] = 40; out[n++] = 102; out[n++] = 95;
        out[n++] = 48 + (id / 10) % 10;
        out[n++] = 48 + id % 10;
        out[n++] = 32; out[n++] = 61; out[n++] = 61; out[n++] = 32;
        out[n++] = 48 + (tok / 10) % 10;
        out[n++] = 48 + tok % 10;
        out[n++] = 41; out[n++] = 32; out[n++] = 123; out[n++] = 32;
        out[n++] = 103; out[n++] = 111; out[n++] = 40;
        out[n++] = 48 + (tok / 100) % 10;
        out[n++] = 48 + (tok / 10) % 10;
        out[n++] = 48 + tok % 10;
        out[n++] = 41; out[n++] = 59; out[n++] = 32; out[n++] = 125;
    } else if (kind == 3) {
        /* "  // blk_" + 3d + " " + 4 alpha */
        out[n++] = 32; out[n++] = 32; out[n++] = 47; out[n++] = 47; out[n++] = 32;
        out[n++] = 98; out[n++] = 108; out[n++] = 107; out[n++] = 95;
        out[n++] = 48 + (id / 100) % 10;
        out[n++] = 48 + (id / 10) % 10;
        out[n++] = 48 + id % 10;
        out[n++] = 32;
        out[n++] = 97 + (tok % 26);
        out[n++] = 97 + ((tok / 26) % 26);
        out[n++] = 97 + ((tok / 676) % 26);
        out[n++] = 97 + ((tok / 17576) % 26);
    } else if (kind == 4) {
        /* "}" */
        out[n++] = 125;
    } else {
        /* empty line */
        n = 0;
    }
    return n;
}

static void generate_pair(int64_t pair_idx, LineDoc *a, LineDoc *b) {
    int64_t n_base = (int64_t)BASE_LINES + (pair_idx % 5) * 32;
    doc_init(a, n_base + 96);
    doc_init(b, n_base + 96);

    int64_t s = ((int64_t)SEED_BASE + pair_idx * (int64_t)SEED_STRIDE) & (int64_t)M31;
    int64_t line_buf[48];
    int64_t alt_buf[48];

    for (int64_t i = 0; i < n_base; ++i) {
        s = lcg_next(s);
        int64_t kind = (s >> 16) % 6;
        int64_t tok = (s >> 3) & 65535;
        int64_t len = format_line(line_buf, kind, i, tok);

        s = lcg_next(s);
        int64_t p = (s >> 16) & 63;
        if (p < 50) {
            doc_append_line(a, line_buf, len);
            doc_append_line(b, line_buf, len);
        } else if (p < 54) {
            doc_append_line(a, line_buf, len);
        } else if (p < 58) {
            doc_append_line(a, line_buf, len);
            doc_append_line(b, line_buf, len);
            s = lcg_next(s);
            int64_t ik = (s >> 16) % 5;
            int64_t it = (s >> 3) & 65535;
            int64_t ilen = format_line(alt_buf, ik, i + 1000, it);
            doc_append_line(b, alt_buf, ilen);
        } else if (p < 62) {
            doc_append_line(a, line_buf, len);
            s = lcg_next(s);
            int64_t rk = (s >> 16) % 4;
            int64_t rt = (s >> 3) & 65535;
            int64_t rlen = format_line(alt_buf, rk, i + 2000, rt);
            doc_append_line(b, alt_buf, rlen);
        } else if (p == 62) {
            doc_append_line(a, line_buf, len);
            for (int64_t q = 0; q < 2; ++q) {
                s = lcg_next(s);
                int64_t dk = (s >> 16) % 5;
                int64_t dt = (s >> 3) & 65535;
                int64_t dlen = format_line(alt_buf, dk, i + 3000 + q, dt);
                doc_append_line(a, alt_buf, dlen);
            }
        } else {
            doc_append_line(a, line_buf, len);
            doc_append_line(b, line_buf, len);
            for (int64_t q = 0; q < 2; ++q) {
                s = lcg_next(s);
                int64_t ik = (s >> 16) % 5;
                int64_t it = (s >> 3) & 65535;
                int64_t ilen = format_line(alt_buf, ik, i + 4000 + q, it);
                doc_append_line(b, alt_buf, ilen);
            }
        }
    }
}

static int lines_equal(const LineDoc *a, int64_t ai, const LineDoc *b, int64_t bi) {
    if (a->hashes[ai] != b->hashes[bi]) {
        return 0;
    }
    int64_t as = a->offs[ai];
    int64_t ae = a->offs[ai + 1];
    int64_t bs = b->offs[bi];
    int64_t be = b->offs[bi + 1];
    int64_t alen = ae - as;
    if (alen != be - bs) {
        return 0;
    }
    for (int64_t k = 0; k < alen; ++k) {
        if (a->buf[as + k] != b->buf[bs + k]) {
            return 0;
        }
    }
    return 1;
}

static int64_t tr_get(const int64_t *trace, int64_t d, int64_t k) {
    int64_t idx = (d * (d + 1)) / 2 + (k + d) / 2;
    return trace[idx];
}

static MyersRes myers_ses(const LineDoc *a, const LineDoc *b) {
    int64_t n = a->n_lines;
    int64_t m = b->n_lines;
    int64_t max_d = n + m;
    int64_t v_len = 2 * max_d + 1;
    int64_t *v = (int64_t *)calloc((size_t)v_len, sizeof(int64_t));
    int64_t tr_cap = 4096;
    int64_t tr_len = 0;
    int64_t *trace = (int64_t *)malloc((size_t)tr_cap * sizeof(int64_t));
    if (!v || !trace) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    int64_t ses_d = 0;
    int64_t snake_steps = 0;
    int found = 0;

    for (int64_t d = 0; d <= max_d && !found; ++d) {
        if (tr_len + d + 1 > tr_cap) {
            while (tr_len + d + 1 > tr_cap) {
                tr_cap *= 2;
            }
            trace = (int64_t *)realloc(trace, (size_t)tr_cap * sizeof(int64_t));
            if (!trace) {
                fprintf(stderr, "oom\n");
                exit(2);
            }
        }
        for (int64_t k = -d; k <= d; k += 2) {
            int64_t x = 0;
            if (d == 0) {
                x = 0;
            } else if (k == -d || (k != d && v[k - 1 + max_d] < v[k + 1 + max_d])) {
                x = v[k + 1 + max_d];
            } else {
                x = v[k - 1 + max_d] + 1;
            }
            int64_t y = x - k;
            while (x < n && y < m && lines_equal(a, x, b, y)) {
                x += 1;
                y += 1;
                snake_steps += 1;
            }
            v[k + max_d] = x;
            trace[tr_len++] = x;
            if (x >= n && y >= m) {
                ses_d = d;
                found = 1;
                break;
            }
        }
    }

    int64_t *rev = (int64_t *)malloc((size_t)(n + m + 1) * sizeof(int64_t));
    if (!rev) {
        fprintf(stderr, "oom\n");
        exit(2);
    }
    int64_t rlen = 0;
    int64_t x = n;
    int64_t y = m;

    for (int64_t d = ses_d; d >= 1; --d) {
        int64_t k = x - y;
        int64_t pd = d - 1;
        int64_t prev_k = 0;
        if (k == -d || (k != d && tr_get(trace, pd, k - 1) < tr_get(trace, pd, k + 1))) {
            prev_k = k + 1;
        } else {
            prev_k = k - 1;
        }
        int64_t prev_x = tr_get(trace, pd, prev_k);
        int64_t prev_y = prev_x - prev_k;
        while (x > prev_x && y > prev_y) {
            rev[rlen++] = OP_EQ;
            x -= 1;
            y -= 1;
        }
        if (x == prev_x) {
            rev[rlen++] = OP_INS;
            y -= 1;
        } else {
            rev[rlen++] = OP_DEL;
            x -= 1;
        }
    }
    while (x > 0 && y > 0) {
        rev[rlen++] = OP_EQ;
        x -= 1;
        y -= 1;
    }

    int64_t *ops = (int64_t *)malloc((size_t)(rlen + 1) * sizeof(int64_t));
    if (!ops) {
        fprintf(stderr, "oom\n");
        exit(2);
    }
    for (int64_t i = 0; i < rlen; ++i) {
        ops[i] = rev[rlen - 1 - i];
    }

    free(v);
    free(trace);
    free(rev);

    MyersRes res;
    res.ops = ops;
    res.op_len = rlen;
    res.ses_d = ses_d;
    res.snake_steps = snake_steps;
    return res;
}

static int64_t verify_ses(const LineDoc *a, const LineDoc *b, const MyersRes *mr) {
    int64_t ai = 0;
    int64_t bi = 0;
    int64_t ed = 0;
    int64_t err = 0;
    for (int64_t i = 0; i < mr->op_len; ++i) {
        int64_t op = mr->ops[i];
        if (op == OP_EQ) {
            if (ai >= a->n_lines || bi >= b->n_lines || !lines_equal(a, ai, b, bi)) {
                err += 1;
            }
            ai += 1;
            bi += 1;
        } else if (op == OP_DEL) {
            ai += 1;
            ed += 1;
        } else {
            bi += 1;
            ed += 1;
        }
    }
    if (ai != a->n_lines || bi != b->n_lines || ed != mr->ses_d) {
        err += 1;
    }
    return err;
}

static UdiffRes emit_unified_diff(const LineDoc *a, const LineDoc *b, const MyersRes *mr) {
    UdiffRes res;
    memset(&res, 0, sizeof(res));
    res.h_udiff = fnv_init();

    int64_t nops = mr->op_len;
    int64_t *a_pos = (int64_t *)malloc((size_t)(nops + 1) * sizeof(int64_t));
    int64_t *b_pos = (int64_t *)malloc((size_t)(nops + 1) * sizeof(int64_t));
    if (!a_pos || !b_pos) {
        fprintf(stderr, "oom\n");
        exit(2);
    }
    int64_t ai = 0;
    int64_t bi = 0;
    for (int64_t i = 0; i < nops; ++i) {
        a_pos[i] = ai;
        b_pos[i] = bi;
        int64_t op = mr->ops[i];
        if (op == OP_EQ) {
            res.eq_lines += 1;
            ai += 1;
            bi += 1;
        } else if (op == OP_DEL) {
            res.del_lines += 1;
            ai += 1;
        } else {
            res.ins_lines += 1;
            bi += 1;
        }
    }
    a_pos[nops] = ai;
    b_pos[nops] = bi;

    int64_t pos = 0;
    while (pos < nops) {
        while (pos < nops && mr->ops[pos] == OP_EQ) {
            pos += 1;
        }
        if (pos >= nops) {
            break;
        }
        int64_t h_start = (pos >= (int64_t)CTX_LINES) ? (pos - (int64_t)CTX_LINES) : 0;
        int64_t last_chg = pos;
        int64_t eq_streak = 0;
        int64_t j = pos + 1;
        while (j < nops && eq_streak <= 2 * (int64_t)CTX_LINES) {
            if (mr->ops[j] == OP_EQ) {
                eq_streak += 1;
            } else {
                eq_streak = 0;
                last_chg = j;
            }
            j += 1;
        }
        int64_t h_end = last_chg + 1 + (int64_t)CTX_LINES;
        if (h_end > nops) {
            h_end = nops;
        }

        int64_t a0 = a_pos[h_start];
        int64_t b0 = b_pos[h_start];
        int64_t ac = a_pos[h_end] - a0;
        int64_t bc = b_pos[h_end] - b0;
        int64_t a_disp = (ac == 0) ? a0 : (a0 + 1);
        int64_t b_disp = (bc == 0) ? b0 : (b0 + 1);

        U64 hu = res.h_udiff;
        int64_t nb = res.udiff_bytes;
        /* "@@ -" */
        hu = fnv_byte(fnv_byte(fnv_byte(fnv_byte(hu, 64), 64), 32), 45);
        nb += 4;
        hu = fnv_dec(hu, a_disp, &nb);
        hu = fnv_byte(hu, 44);
        nb += 1;
        hu = fnv_dec(hu, ac, &nb);
        /* " +" */
        hu = fnv_byte(fnv_byte(hu, 32), 43);
        nb += 2;
        hu = fnv_dec(hu, b_disp, &nb);
        hu = fnv_byte(hu, 44);
        nb += 1;
        hu = fnv_dec(hu, bc, &nb);
        /* " @@\n" */
        hu = fnv_byte(fnv_byte(fnv_byte(fnv_byte(hu, 32), 64), 64), 10);
        nb += 4;

        for (int64_t k = h_start; k < h_end; ++k) {
            int64_t op = mr->ops[k];
            if (op == OP_EQ) {
                int64_t li = a_pos[k];
                int64_t ls = a->offs[li];
                int64_t le = a->offs[li + 1];
                hu = fnv_byte(fnv_slice(fnv_byte(hu, 32), a->buf, ls, le), 10);
                nb += (le - ls) + 2;
                res.ctx_lines += 1;
            } else if (op == OP_DEL) {
                int64_t li = a_pos[k];
                int64_t ls = a->offs[li];
                int64_t le = a->offs[li + 1];
                hu = fnv_byte(fnv_slice(fnv_byte(hu, 45), a->buf, ls, le), 10);
                nb += (le - ls) + 2;
            } else {
                int64_t li = b_pos[k];
                int64_t ls = b->offs[li];
                int64_t le = b->offs[li + 1];
                hu = fnv_byte(fnv_slice(fnv_byte(hu, 43), b->buf, ls, le), 10);
                nb += (le - ls) + 2;
            }
        }
        res.h_udiff = hu;
        res.udiff_bytes = nb;
        res.hunks += 1;
        pos = h_end;
    }

    free(a_pos);
    free(b_pos);
    return res;
}

static void run_pair(int64_t pair_idx, BenchSummary *sum) {
    LineDoc a;
    LineDoc b;
    generate_pair(pair_idx, &a, &b);

    MyersRes mr = myers_ses(&a, &b);
    int64_t verr = verify_ses(&a, &b, &mr);
    UdiffRes ur = emit_unified_diff(&a, &b, &mr);

    if (ur.del_lines + ur.ins_lines != mr.ses_d) {
        verr += 1;
    }
    if (ur.eq_lines + ur.del_lines != a.n_lines || ur.eq_lines + ur.ins_lines != b.n_lines) {
        verr += 1;
    }

    sum->total_a_lines += a.n_lines;
    sum->total_b_lines += b.n_lines;
    sum->total_ses_d += mr.ses_d;
    if (mr.ses_d > sum->max_ses_d) {
        sum->max_ses_d = mr.ses_d;
    }
    sum->total_snakes += mr.snake_steps;
    sum->total_hunks += ur.hunks;
    sum->eq_lines += ur.eq_lines;
    sum->del_lines += ur.del_lines;
    sum->ins_lines += ur.ins_lines;
    sum->ctx_lines += ur.ctx_lines;
    sum->udiff_bytes += ur.udiff_bytes;
    sum->verify_err += verr;
    sum->h_udiff = fnv_u64(sum->h_udiff, ur.h_udiff);

    U64 hb = sum->h;
    hb = fnv_u64(hb, ur.h_udiff);
    hb = fnv_i64(hb, mr.ses_d);
    hb = fnv_i64(hb, mr.snake_steps);
    hb = fnv_i64(hb, ur.hunks);
    hb = fnv_i64(hb, ur.udiff_bytes);
    sum->h = hb;

    free(mr.ops);
    doc_free(&a);
    doc_free(&b);
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int64_t d = (int64_t)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + d;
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
    int64_t total_pairs = (int64_t)BASE_PAIRS * scale;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h_udiff = fnv_init();
    sum.h = fnv_init();

    for (int64_t p = 0; p < total_pairs; ++p) {
        run_pair(p, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_pairs);
    hf = fnv_i64(hf, sum.total_a_lines);
    hf = fnv_i64(hf, sum.total_b_lines);
    hf = fnv_i64(hf, sum.total_ses_d);
    hf = fnv_i64(hf, sum.max_ses_d);
    hf = fnv_i64(hf, sum.total_snakes);
    hf = fnv_i64(hf, sum.total_hunks);
    hf = fnv_i64(hf, sum.eq_lines);
    hf = fnv_i64(hf, sum.del_lines);
    hf = fnv_i64(hf, sum.ins_lines);
    hf = fnv_i64(hf, sum.ctx_lines);
    hf = fnv_i64(hf, sum.udiff_bytes);
    hf = fnv_u64(hf, sum.h_udiff);

    int64_t ok = (sum.verify_err == 0 &&
                  sum.total_ses_d > 0 &&
                  sum.total_hunks > 0 &&
                  sum.del_lines + sum.ins_lines == sum.total_ses_d &&
                  sum.eq_lines + sum.del_lines == sum.total_a_lines &&
                  sum.eq_lines + sum.ins_lines == sum.total_b_lines)
                     ? 1
                     : 0;

    printf(
        "coreutils_diff_myers_ses scale=%" PRId64 " pairs=%" PRId64
        " a_lines=%" PRId64 " b_lines=%" PRId64 " ses_d=%" PRId64
        " max_d=%" PRId64 " snakes=%" PRId64 " hunks=%" PRId64
        " eq=%" PRId64 " del=%" PRId64 " ins=%" PRId64 " ctx=%" PRId64
        " udiff_bytes=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_pairs,
        sum.total_a_lines,
        sum.total_b_lines,
        sum.total_ses_d,
        sum.max_ses_d,
        sum.total_snakes,
        sum.total_hunks,
        sum.eq_lines,
        sum.del_lines,
        sum.ins_lines,
        sum.ctx_lines,
        sum.udiff_bytes,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
