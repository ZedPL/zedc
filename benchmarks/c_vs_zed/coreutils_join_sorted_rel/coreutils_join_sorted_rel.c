/*
 * Sorted Relational Equi-Join (`join -t, -1 1 -2 1`) with Many-to-Many Key Groups,
 * Outer-Unpaired Tracking (`-a 1`, `-a 2`), Sort-Order Verification & Negative Control (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_join_sorted_rel.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_TABLES = 128,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 192837465,
    SEED_STRIDE = 31415927,
    ASCII_LF = 10,
    ASCII_COMMA = 44,
    ASCII_DASH = 45,
    ASCII_ZERO = 48,
    ASCII_UPPER_A = 65,
    ASCII_LOWER_A = 97,
    ASCII_LOWER_K = 107,
    MODE_INNER = 0,
    MODE_LEFT = 1,
    MODE_RIGHT = 2,
    MODE_FULL = 3,
    KEY_WIDTH = 7,
    MAX_ROW_BYTES = 24,
    MAX_OUT_ROW_BYTES = 36,
    MAX_GROUP_MULT = 7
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
    int64_t len;
    int64_t rows;
} ByteTable;

typedef struct {
    int64_t n_rows;
    int64_t *rec_start;
    int64_t *key_end;
    int64_t *rec_end;
    int64_t order_err;
    int64_t fmt_err;
} CsvIndex;

typedef struct {
    int64_t *out_buf;
    int64_t out_len;
    int64_t out_rows;
    int64_t joined_rows;
    int64_t left_matched;
    int64_t right_matched;
    int64_t unpaired_left;
    int64_t unpaired_right;
    int64_t matched_groups;
    int64_t max_group_prod;
} JoinResult;

typedef struct {
    int64_t total_left;
    int64_t total_right;
    int64_t total_joined;
    int64_t total_out;
    int64_t total_ul;
    int64_t total_ur;
    int64_t total_groups;
    int64_t max_group;
    int64_t total_bytes;
    int64_t neg_passed;
    int64_t verify_err;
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

static U64 fnv_bytes(U64 h, const int64_t *buf, int64_t len) {
    for (int64_t i = 0; i < len; ++i) {
        h = fnv_byte(h, buf[i]);
    }
    return h;
}

static int64_t cmp_slices(
    const int64_t *a,
    int64_t a0,
    int64_t a1,
    const int64_t *b,
    int64_t b0,
    int64_t b1
) {
    int64_t la = a1 - a0;
    int64_t lb = b1 - b0;
    int64_t n = (la < lb) ? la : lb;
    for (int64_t k = 0; k < n; ++k) {
        int64_t ba = a[a0 + k];
        int64_t bb = b[b0 + k];
        if (ba != bb) {
            return (ba < bb) ? -1 : 1;
        }
    }
    if (la < lb) {
        return -1;
    }
    if (la > lb) {
        return 1;
    }
    return 0;
}

static int64_t append_key(int64_t *buf, int64_t pos, int64_t kval) {
    buf[pos] = ASCII_LOWER_K;
    int64_t d5 = (kval / 100000) % 10;
    int64_t d4 = (kval / 10000) % 10;
    int64_t d3 = (kval / 1000) % 10;
    int64_t d2 = (kval / 100) % 10;
    int64_t d1 = (kval / 10) % 10;
    int64_t d0 = kval % 10;
    buf[pos + 1] = ASCII_ZERO + d5;
    buf[pos + 2] = ASCII_ZERO + d4;
    buf[pos + 3] = ASCII_ZERO + d3;
    buf[pos + 4] = ASCII_ZERO + d2;
    buf[pos + 5] = ASCII_ZERO + d1;
    buf[pos + 6] = ASCII_ZERO + d0;
    return pos + KEY_WIDTH;
}

static int64_t append_record(
    int64_t *buf,
    int64_t pos,
    int64_t kval,
    int64_t *state,
    int64_t side_tag
) {
    int64_t s = lcg_next(*state);
    pos = append_key(buf, pos, kval);
    buf[pos++] = ASCII_COMMA;

    int64_t c0 = ASCII_UPPER_A + (((s >> 8) + side_tag * 7) % 26);
    int64_t ndig = 2 + ((s >> 14) % 3);
    int64_t num = (s >> 17) % 10000;
    buf[pos++] = c0;
    if (ndig >= 4) {
        buf[pos++] = ASCII_ZERO + ((num / 1000) % 10);
    }
    if (ndig >= 3) {
        buf[pos++] = ASCII_ZERO + ((num / 100) % 10);
    }
    buf[pos++] = ASCII_ZERO + ((num / 10) % 10);
    buf[pos++] = ASCII_ZERO + (num % 10);

    buf[pos++] = ASCII_COMMA;
    s = lcg_next(s);
    int64_t nlet = 2 + ((s >> 8) % 4);
    for (int64_t k = 0; k < nlet; ++k) {
        s = lcg_next(s);
        buf[pos++] = ASCII_LOWER_A + ((s >> 10) % 26);
    }
    buf[pos++] = ASCII_LF;
    *state = s;
    return pos;
}

static void gen_table_pair(int64_t inst_idx, ByteTable *left_out, ByteTable *right_out) {
    int64_t n_keys = 192 + (inst_idx % 4) * 64;
    int64_t cap = (n_keys * MAX_GROUP_MULT + 16) * MAX_ROW_BYTES;
    int64_t *lbuf = (int64_t *)calloc((size_t)cap, sizeof(int64_t));
    int64_t *rbuf = (int64_t *)calloc((size_t)cap, sizeof(int64_t));
    if (!lbuf || !rbuf) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    int64_t s = lcg_next((SEED_BASE + inst_idx * SEED_STRIDE) & M31);
    int64_t kval = 10000 + (inst_idx % 7) * 17;
    int64_t lpos = 0;
    int64_t rpos = 0;
    int64_t lrows = 0;
    int64_t rrows = 0;

    for (int64_t ki = 0; ki < n_keys; ++ki) {
        s = lcg_next(s);
        kval += 1 + ((s >> 8) % 9);
        s = lcg_next(s);
        int64_t r = (s >> 8) % 100;
        int64_t lc = 0;
        int64_t rc = 0;
        if (r < 18) {
            lc = 1 + ((s >> 16) % 3);
            rc = 0;
        } else if (r < 36) {
            lc = 0;
            rc = 1 + ((s >> 16) % 3);
        } else if (r < 66) {
            lc = 1;
            rc = 1;
        } else if (r < 84) {
            lc = 1 + ((s >> 16) % 3);
            rc = 1 + ((s >> 19) % 3);
        } else if (r < 96) {
            lc = 2 + ((s >> 16) % 4);
            rc = 2 + ((s >> 19) % 4);
        } else {
            lc = 4 + ((s >> 16) % 4);
            rc = 4 + ((s >> 19) % 4);
        }
        for (int64_t a = 0; a < lc; ++a) {
            lpos = append_record(lbuf, lpos, kval, &s, 0);
            lrows += 1;
        }
        for (int64_t b = 0; b < rc; ++b) {
            rpos = append_record(rbuf, rpos, kval, &s, 1);
            rrows += 1;
        }
    }

    left_out->buf = lbuf;
    left_out->len = lpos;
    left_out->rows = lrows;
    right_out->buf = rbuf;
    right_out->len = rpos;
    right_out->rows = rrows;
}

static CsvIndex index_csv_table(const int64_t *buf, int64_t len, int64_t cap_rows) {
    int64_t alloc_n = (cap_rows > 0) ? cap_rows : 1;
    int64_t *rec_start = (int64_t *)calloc((size_t)alloc_n, sizeof(int64_t));
    int64_t *key_end = (int64_t *)calloc((size_t)alloc_n, sizeof(int64_t));
    int64_t *rec_end = (int64_t *)calloc((size_t)alloc_n, sizeof(int64_t));
    if (!rec_start || !key_end || !rec_end) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    int64_t pos = 0;
    int64_t nrows = 0;
    int64_t order_err = 0;
    int64_t fmt_err = 0;

    while (pos < len) {
        int64_t rs = pos;
        int64_t ke = -1;
        int64_t commas = 0;
        while (pos < len && buf[pos] != ASCII_LF) {
            if (buf[pos] == ASCII_COMMA) {
                if (ke < 0) {
                    ke = pos;
                }
                commas += 1;
            }
            pos += 1;
        }
        int64_t re = pos;
        if (pos < len && buf[pos] == ASCII_LF) {
            pos += 1;
        } else {
            fmt_err += 1;
        }
        if (ke <= rs || commas != 2) {
            fmt_err += 1;
        }
        if (nrows > 0 && ke > rs) {
            int64_t prev_rs = rec_start[nrows - 1];
            int64_t prev_ke = key_end[nrows - 1];
            if (cmp_slices(buf, prev_rs, prev_ke, buf, rs, ke) > 0) {
                order_err += 1;
            }
        }
        if (nrows < alloc_n) {
            rec_start[nrows] = rs;
            key_end[nrows] = (ke > rs) ? ke : re;
            rec_end[nrows] = re;
        }
        nrows += 1;
    }

    CsvIndex idx;
    idx.n_rows = nrows;
    idx.rec_start = rec_start;
    idx.key_end = key_end;
    idx.rec_end = rec_end;
    idx.order_err = order_err;
    idx.fmt_err = fmt_err;
    return idx;
}

static void free_csv_index(CsvIndex *idx) {
    free(idx->rec_start);
    free(idx->key_end);
    free(idx->rec_end);
}

static int64_t copy_slice(int64_t *dst, int64_t pos, const int64_t *src, int64_t s0, int64_t s1) {
    for (int64_t k = s0; k < s1; ++k) {
        dst[pos++] = src[k];
    }
    return pos;
}

static int64_t emit_joined_row(
    int64_t *out,
    int64_t pos,
    const int64_t *lbuf,
    int64_t l_rs,
    int64_t l_ke,
    int64_t l_re,
    const int64_t *rbuf,
    int64_t r_ke,
    int64_t r_re
) {
    pos = copy_slice(out, pos, lbuf, l_rs, l_ke);
    pos = copy_slice(out, pos, lbuf, l_ke, l_re);
    pos = copy_slice(out, pos, rbuf, r_ke, r_re);
    out[pos++] = ASCII_LF;
    return pos;
}

static int64_t emit_unpaired_left(
    int64_t *out,
    int64_t pos,
    const int64_t *lbuf,
    int64_t l_rs,
    int64_t l_re
) {
    pos = copy_slice(out, pos, lbuf, l_rs, l_re);
    out[pos++] = ASCII_COMMA;
    out[pos++] = ASCII_DASH;
    out[pos++] = ASCII_COMMA;
    out[pos++] = ASCII_DASH;
    out[pos++] = ASCII_LF;
    return pos;
}

static int64_t emit_unpaired_right(
    int64_t *out,
    int64_t pos,
    const int64_t *rbuf,
    int64_t r_rs,
    int64_t r_ke,
    int64_t r_re
) {
    pos = copy_slice(out, pos, rbuf, r_rs, r_ke);
    out[pos++] = ASCII_COMMA;
    out[pos++] = ASCII_DASH;
    out[pos++] = ASCII_COMMA;
    out[pos++] = ASCII_DASH;
    pos = copy_slice(out, pos, rbuf, r_ke, r_re);
    out[pos++] = ASCII_LF;
    return pos;
}

static int64_t find_group_end(const int64_t *buf, const CsvIndex *idx, int64_t start) {
    int64_t ks0 = idx->rec_start[start];
    int64_t ke0 = idx->key_end[start];
    int64_t cur = start + 1;
    while (cur < idx->n_rows) {
        if (cmp_slices(buf, ks0, ke0, buf, idx->rec_start[cur], idx->key_end[cur]) != 0) {
            break;
        }
        cur += 1;
    }
    return cur;
}

static JoinResult exec_sorted_join(
    const ByteTable *lt,
    const CsvIndex *li,
    const ByteTable *rt,
    const CsvIndex *ri,
    int64_t mode
) {
    int64_t out_cap = (li->n_rows * MAX_GROUP_MULT + ri->n_rows + 16) * MAX_OUT_ROW_BYTES;
    int64_t *out = (int64_t *)calloc((size_t)out_cap, sizeof(int64_t));
    if (!out) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    int64_t emit_l = (mode == MODE_LEFT || mode == MODE_FULL) ? 1 : 0;
    int64_t emit_r = (mode == MODE_RIGHT || mode == MODE_FULL) ? 1 : 0;

    int64_t i = 0;
    int64_t j = 0;
    int64_t opos = 0;
    int64_t out_rows = 0;
    int64_t joined_rows = 0;
    int64_t left_matched = 0;
    int64_t right_matched = 0;
    int64_t unpaired_left = 0;
    int64_t unpaired_right = 0;
    int64_t matched_groups = 0;
    int64_t max_group_prod = 0;

    while (i < li->n_rows && j < ri->n_rows) {
        int64_t c = cmp_slices(
            lt->buf,
            li->rec_start[i],
            li->key_end[i],
            rt->buf,
            ri->rec_start[j],
            ri->key_end[j]
        );
        if (c < 0) {
            int64_t i_end = find_group_end(lt->buf, li, i);
            unpaired_left += (i_end - i);
            if (emit_l) {
                for (int64_t p = i; p < i_end; ++p) {
                    opos = emit_unpaired_left(out, opos, lt->buf, li->rec_start[p], li->rec_end[p]);
                    out_rows += 1;
                }
            }
            i = i_end;
        } else if (c > 0) {
            int64_t j_end = find_group_end(rt->buf, ri, j);
            unpaired_right += (j_end - j);
            if (emit_r) {
                for (int64_t q = j; q < j_end; ++q) {
                    opos = emit_unpaired_right(
                        out,
                        opos,
                        rt->buf,
                        ri->rec_start[q],
                        ri->key_end[q],
                        ri->rec_end[q]
                    );
                    out_rows += 1;
                }
            }
            j = j_end;
        } else {
            int64_t i_end = find_group_end(lt->buf, li, i);
            int64_t j_end = find_group_end(rt->buf, ri, j);
            int64_t gl = i_end - i;
            int64_t gr = j_end - j;
            int64_t prod = gl * gr;
            matched_groups += 1;
            left_matched += gl;
            right_matched += gr;
            joined_rows += prod;
            if (prod > max_group_prod) {
                max_group_prod = prod;
            }
            for (int64_t p = i; p < i_end; ++p) {
                for (int64_t q = j; q < j_end; ++q) {
                    opos = emit_joined_row(
                        out,
                        opos,
                        lt->buf,
                        li->rec_start[p],
                        li->key_end[p],
                        li->rec_end[p],
                        rt->buf,
                        ri->key_end[q],
                        ri->rec_end[q]
                    );
                    out_rows += 1;
                }
            }
            i = i_end;
            j = j_end;
        }
    }

    while (i < li->n_rows) {
        unpaired_left += 1;
        if (emit_l) {
            opos = emit_unpaired_left(out, opos, lt->buf, li->rec_start[i], li->rec_end[i]);
            out_rows += 1;
        }
        i += 1;
    }

    while (j < ri->n_rows) {
        unpaired_right += 1;
        if (emit_r) {
            opos = emit_unpaired_right(
                out,
                opos,
                rt->buf,
                ri->rec_start[j],
                ri->key_end[j],
                ri->rec_end[j]
            );
            out_rows += 1;
        }
        j += 1;
    }

    JoinResult res;
    res.out_buf = out;
    res.out_len = opos;
    res.out_rows = out_rows;
    res.joined_rows = joined_rows;
    res.left_matched = left_matched;
    res.right_matched = right_matched;
    res.unpaired_left = unpaired_left;
    res.unpaired_right = unpaired_right;
    res.matched_groups = matched_groups;
    res.max_group_prod = max_group_prod;
    return res;
}

static int64_t verify_output_csv(const int64_t *buf, int64_t len, int64_t expected_rows) {
    int64_t pos = 0;
    int64_t rows = 0;
    int64_t prev_rs = 0;
    int64_t prev_ke = 0;
    int64_t err = 0;

    while (pos < len) {
        int64_t rs = pos;
        int64_t ke = -1;
        int64_t commas = 0;
        while (pos < len && buf[pos] != ASCII_LF) {
            if (buf[pos] == ASCII_COMMA) {
                if (ke < 0) {
                    ke = pos;
                }
                commas += 1;
            }
            pos += 1;
        }
        if (pos < len && buf[pos] == ASCII_LF) {
            pos += 1;
        } else {
            err += 1;
        }
        if (ke <= rs || commas != 4) {
            err += 1;
        }
        if (rows > 0 && ke > rs) {
            if (cmp_slices(buf, prev_rs, prev_ke, buf, rs, ke) > 0) {
                err += 1;
            }
        }
        prev_rs = rs;
        prev_ke = (ke > rs) ? ke : rs;
        rows += 1;
    }

    if (rows != expected_rows) {
        err += 1;
    }
    return err;
}

static int64_t run_unsorted_neg_control(const ByteTable *lt, const CsvIndex *li) {
    int64_t second = find_group_end(lt->buf, li, 0);
    if (second >= li->n_rows) {
        return 0;
    }
    int64_t r0_s = li->rec_start[0];
    int64_t r0_e = li->rec_end[0];
    int64_t r1_s = li->rec_start[second];
    int64_t r1_e = li->rec_end[second];
    int64_t cap = (r0_e - r0_s + 1) + (r1_e - r1_s + 1) + 4;
    int64_t *neg = (int64_t *)calloc((size_t)cap, sizeof(int64_t));
    if (!neg) {
        fprintf(stderr, "oom\n");
        exit(2);
    }
    int64_t pos = copy_slice(neg, 0, lt->buf, r1_s, r1_e);
    neg[pos++] = ASCII_LF;
    pos = copy_slice(neg, pos, lt->buf, r0_s, r0_e);
    neg[pos++] = ASCII_LF;

    CsvIndex nidx = index_csv_table(neg, pos, 4);
    int64_t passed = (nidx.order_err == 1 && nidx.fmt_err == 0) ? 1 : 0;
    free_csv_index(&nidx);
    free(neg);
    return passed;
}

static void run_instance(int64_t inst_idx, BenchSummary *sum) {
    ByteTable lt;
    ByteTable rt;
    gen_table_pair(inst_idx, &lt, &rt);

    CsvIndex li = index_csv_table(lt.buf, lt.len, lt.rows + 1);
    CsvIndex ri = index_csv_table(rt.buf, rt.len, rt.rows + 1);

    int64_t mode = inst_idx % 4;
    JoinResult jr = exec_sorted_join(&lt, &li, &rt, &ri, mode);

    int64_t exp_out = jr.joined_rows;
    if (mode == MODE_LEFT || mode == MODE_FULL) {
        exp_out += jr.unpaired_left;
    }
    if (mode == MODE_RIGHT || mode == MODE_FULL) {
        exp_out += jr.unpaired_right;
    }

    int64_t inv_err = li.order_err + li.fmt_err + ri.order_err + ri.fmt_err;
    if (li.n_rows != lt.rows || ri.n_rows != rt.rows) {
        inv_err += 1;
    }
    if (jr.left_matched + jr.unpaired_left != li.n_rows) {
        inv_err += 1;
    }
    if (jr.right_matched + jr.unpaired_right != ri.n_rows) {
        inv_err += 1;
    }
    if (jr.out_rows != exp_out) {
        inv_err += 1;
    }
    inv_err += verify_output_csv(jr.out_buf, jr.out_len, exp_out);

    int64_t neg_ok = run_unsorted_neg_control(&lt, &li);
    if (neg_ok != 1) {
        inv_err += 1;
    }

    U64 h = sum->h;
    h = fnv_i64(h, li.n_rows);
    h = fnv_i64(h, ri.n_rows);
    h = fnv_i64(h, jr.joined_rows);
    h = fnv_i64(h, jr.out_rows);
    h = fnv_i64(h, jr.unpaired_left);
    h = fnv_i64(h, jr.unpaired_right);
    h = fnv_i64(h, jr.matched_groups);
    h = fnv_i64(h, jr.max_group_prod);
    h = fnv_bytes(h, jr.out_buf, jr.out_len);

    sum->total_left += li.n_rows;
    sum->total_right += ri.n_rows;
    sum->total_joined += jr.joined_rows;
    sum->total_out += jr.out_rows;
    sum->total_ul += jr.unpaired_left;
    sum->total_ur += jr.unpaired_right;
    sum->total_groups += jr.matched_groups;
    if (jr.max_group_prod > sum->max_group) {
        sum->max_group = jr.max_group_prod;
    }
    sum->total_bytes += jr.out_len;
    sum->neg_passed += neg_ok;
    sum->verify_err += inv_err;
    sum->h = h;

    free(jr.out_buf);
    free_csv_index(&li);
    free_csv_index(&ri);
    free(lt.buf);
    free(rt.buf);
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t a = 0;
    for (size_t i = 0; s[i]; ++i) {
        int64_t d = (int64_t)(unsigned char)s[i] - ASCII_ZERO;
        if (d < 0 || d > 9 || a > 1000000) {
            return 0;
        }
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return (v > 0) ? v : 1;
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
    int64_t total_tables = (int64_t)BASE_TABLES * scale;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t i = 0; i < total_tables; ++i) {
        run_instance(i, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_tables);
    hf = fnv_i64(hf, sum.total_left);
    hf = fnv_i64(hf, sum.total_right);
    hf = fnv_i64(hf, sum.total_joined);
    hf = fnv_i64(hf, sum.total_out);
    hf = fnv_i64(hf, sum.total_ul);
    hf = fnv_i64(hf, sum.total_ur);
    hf = fnv_i64(hf, sum.total_groups);
    hf = fnv_i64(hf, sum.max_group);
    hf = fnv_i64(hf, sum.total_bytes);
    hf = fnv_i64(hf, sum.neg_passed);

    int64_t ok = (sum.verify_err == 0 && sum.neg_passed == total_tables && sum.total_out > 0) ? 1 : 0;

    printf(
        "coreutils_join_sorted_rel scale=%" PRId64 " tables=%" PRId64
        " left_rows=%" PRId64 " right_rows=%" PRId64 " joined_rows=%" PRId64
        " out_rows=%" PRId64 " unpaired_left=%" PRId64 " unpaired_right=%" PRId64
        " groups=%" PRId64 " max_group=%" PRId64 " out_bytes=%" PRId64
        " neg_passed=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_tables,
        sum.total_left,
        sum.total_right,
        sum.total_joined,
        sum.total_out,
        sum.total_ul,
        sum.total_ur,
        sum.total_groups,
        sum.max_group,
        sum.total_bytes,
        sum.neg_passed,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
