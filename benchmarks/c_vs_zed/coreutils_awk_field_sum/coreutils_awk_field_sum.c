/*
 * Coreutils awk-style Field Splitter, Predicate Filter, and Grouped Numeric Aggregator
 * Benchmark (Strict C99, -ffp-contract=off).
 *
 * Bit-exact C99 counterpart to `coreutils_awk_field_sum.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_CHUNKS_BASE = 32,
    RECS_PER_CHUNK = 4096,
    BUF_CAP = 262144,
    N_DEPTS = 8,
    N_REGIONS = 8,
    N_GROUPS = 64,
    MAX_FIELDS = 10,
    LCG_MASK = 2147483647,
    SEED_INIT = 192837465
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t total_records;
    int64_t total_fields;
    int64_t total_matched;
    int64_t grp_cnt[N_GROUPS];
    int64_t grp_qty[N_GROUPS];
    int64_t grp_min_qty[N_GROUPS];
    int64_t grp_max_qty[N_GROUPS];
    double grp_gross[N_GROUPS];
    double grp_net[N_GROUPS];
    double grp_wnet[N_GROUPS];
    double grp_wsum[N_GROUPS];
} AggState;

static int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = (uint64_t)(h.hi ^ whi) * 435ULL
                 + (xlo & 16777215ULL) * 256ULL
                 + (plo >> 32);
    Hash64 out = {(uint32_t)(nhi & 0xffffffffULL), (uint32_t)(plo & 0xffffffffULL)};
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    return fnv64_mix(h, (uint32_t)((uv >> 32) & 0xffffffffULL), (uint32_t)(uv & 0xffffffffULL));
}

static Hash64 fnv64_f64_bits(Hash64 h, double x) {
    double ax = x < 0.0 ? 0.0 - x : x;
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? ax * 1024.0 : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e += 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e -= 1;
    }
    double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
    uint32_t mhi = (uint32_t)((int64_t)t) & 1048575U;
    uint32_t whi = 0U;
    uint32_t wlo = 0U;
    if (x != 0.0) {
        whi = (x < 0.0 ? 2147483648U : 0U) + (uint32_t)e * 1048576U + mhi;
        wlo = (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0));
    }
    return fnv64_mix(h, whi, wlo);
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int buf_push_uint(uint8_t *buf, int pos, int64_t v) {
    uint8_t tmp[24];
    int n = 0;
    if (v == 0) {
        buf[pos++] = (uint8_t)'0';
        return pos;
    }
    while (v > 0) {
        tmp[n++] = (uint8_t)('0' + (v % 10));
        v /= 10;
    }
    while (n > 0) {
        buf[pos++] = tmp[--n];
    }
    return pos;
}

static int buf_push_int(uint8_t *buf, int pos, int64_t v) {
    if (v < 0) {
        buf[pos++] = (uint8_t)'-';
        return buf_push_uint(buf, pos, -v);
    }
    return buf_push_uint(buf, pos, v);
}

static int buf_push_fixed(uint8_t *buf, int pos, int64_t scaled, int digits) {
    int64_t base = (digits == 2) ? 100 : 1000;
    int64_t whole = scaled / base;
    int64_t frac = scaled % base;
    pos = buf_push_uint(buf, pos, whole);
    buf[pos++] = (uint8_t)'.';
    if (digits == 3) {
        buf[pos++] = (uint8_t)('0' + (frac / 100) % 10);
    }
    buf[pos++] = (uint8_t)('0' + (frac / 10) % 10);
    buf[pos++] = (uint8_t)('0' + (frac % 10));
    return pos;
}

static int buf_push_status(uint8_t *buf, int pos, int st) {
    static const char *const NAMES[4] = {"OK", "PEND", "HOLD", "VOID"};
    const char *s = NAMES[st & 3];
    for (int i = 0; s[i] != '\0'; i++) {
        buf[pos++] = (uint8_t)s[i];
    }
    return pos;
}

static int emit_record(
    uint8_t *buf, int pos, int r, int64_t rid, uint8_t delim, int64_t dept,
    int64_t reg, int st_code, int64_t qty, int64_t price_c, int64_t disc_bps, int64_t weight_m
) {
    if (r % 29 == 0) {
        buf[pos++] = '#';
        buf[pos++] = ' ';
        pos = buf_push_uint(buf, pos, 100000 + rid);
        buf[pos++] = '\n';
        return pos;
    }
    if (r % 37 == 0) {
        pos = buf_push_uint(buf, pos, 100000 + rid);
        buf[pos++] = delim;
        buf[pos++] = 'D';
        buf[pos++] = (uint8_t)('0' + dept);
        buf[pos++] = delim;
        buf[pos++] = 'R';
        buf[pos++] = (uint8_t)('0' + reg);
        buf[pos++] = '\n';
        return pos;
    }
    if ((r & 3) == 0) {
        buf[pos++] = ' ';
    }
    pos = buf_push_uint(buf, pos, 100000 + rid);
    buf[pos++] = delim;
    buf[pos++] = 'D';
    buf[pos++] = (uint8_t)('0' + dept);
    buf[pos++] = delim;
    buf[pos++] = 'R';
    buf[pos++] = (uint8_t)('0' + reg);
    buf[pos++] = delim;
    if ((r & 1) == 1) {
        buf[pos++] = ' ';
    }
    pos = buf_push_status(buf, pos, st_code);
    if ((r & 1) == 1) {
        buf[pos++] = ' ';
    }
    buf[pos++] = delim;
    pos = buf_push_int(buf, pos, qty);
    buf[pos++] = delim;
    pos = buf_push_fixed(buf, pos, price_c, 2);
    buf[pos++] = delim;
    pos = buf_push_uint(buf, pos, disc_bps);
    buf[pos++] = delim;
    pos = buf_push_fixed(buf, pos, weight_m, 3);
    buf[pos++] = '\n';
    return pos;
}

static int generate_chunk(uint8_t *buf, int chunk_idx, uint8_t delim, int64_t *seed_io) {
    int pos = 0;
    int64_t s = *seed_io;
    for (int r = 0; r < RECS_PER_CHUNK; r++) {
        int64_t rid = (int64_t)chunk_idx * RECS_PER_CHUNK + r;
        s = lcg_next(s);
        int64_t dept = (s >> 16) & 7;
        s = lcg_next(s);
        int64_t reg = (s >> 16) & 7;
        s = lcg_next(s);
        int st = (int)((s >> 16) % 10);
        int st_code = (st < 5) ? 0 : (st < 7 ? 1 : (st < 9 ? 2 : 3));
        s = lcg_next(s);
        int64_t qty = ((s >> 14) % 126) - 5;
        s = lcg_next(s);
        int64_t price_c = 500 + ((s >> 12) % 49500);
        s = lcg_next(s);
        int64_t disc_bps = (s >> 14) % 2501;
        s = lcg_next(s);
        int64_t weight_m = 250 + ((s >> 12) % 4750);
        pos = emit_record(
            buf, pos, r, rid, delim, dept, reg, st_code, qty, price_c, disc_bps, weight_m
        );
    }
    *seed_io = s;
    return pos;
}

static int parse_int_field(const uint8_t *buf, int lo, int hi, int64_t *out) {
    if (lo >= hi) {
        return 0;
    }
    int neg = (buf[lo] == '-');
    int i = neg ? lo + 1 : lo;
    if (i >= hi) {
        return 0;
    }
    int64_t acc = 0;
    for (; i < hi; i++) {
        int d = (int)buf[i] - '0';
        if (d < 0 || d > 9) {
            return 0;
        }
        acc = acc * 10 + d;
    }
    *out = neg ? -acc : acc;
    return 1;
}

static int parse_dec_field(const uint8_t *buf, int lo, int hi, double frac_scale, double *out) {
    if (lo >= hi) {
        return 0;
    }
    int64_t whole = 0;
    int64_t frac = 0;
    int seen_dot = 0;
    for (int i = lo; i < hi; i++) {
        uint8_t c = buf[i];
        if (c == '.' && !seen_dot) {
            seen_dot = 1;
        } else {
            int d = (int)c - '0';
            if (d < 0 || d > 9) {
                return 0;
            }
            if (!seen_dot) {
                whole = whole * 10 + d;
            } else {
                frac = frac * 10 + d;
            }
        }
    }
    *out = (double)whole + (double)frac * frac_scale;
    return 1;
}

static int is_valid_status(const uint8_t *buf, int lo, int hi) {
    int len = hi - lo;
    if (len == 2 && buf[lo] == 'O' && buf[lo + 1] == 'K') {
        return 1;
    }
    return len == 4 && buf[lo] == 'P' && buf[lo + 1] == 'E'
        && buf[lo + 2] == 'N' && buf[lo + 3] == 'D';
}

static int split_fields(
    const uint8_t *buf, int line_lo, int line_hi, uint8_t delim, int *f_lo, int *f_hi
) {
    int nf = 0;
    int cur = line_lo;
    while (cur <= line_hi && nf < MAX_FIELDS) {
        int end = cur;
        while (end < line_hi && buf[end] != delim) {
            end++;
        }
        int a = cur;
        int b = end;
        while (a < b && (buf[a] == ' ' || buf[a] == '\t')) {
            a++;
        }
        while (b > a && (buf[b - 1] == ' ' || buf[b - 1] == '\t')) {
            b--;
        }
        f_lo[nf] = a;
        f_hi[nf] = b;
        nf++;
        cur = end + 1;
    }
    return nf;
}

static void process_record(
    const uint8_t *buf, int line_lo, int line_hi, uint8_t delim, AggState *st
) {
    int f_lo[MAX_FIELDS];
    int f_hi[MAX_FIELDS];
    int nf = split_fields(buf, line_lo, line_hi, delim, f_lo, f_hi);
    st->total_records += 1;
    st->total_fields += nf;
    if (nf != 8 || f_lo[0] >= f_hi[0] || buf[f_lo[0]] == '#'
        || f_hi[1] - f_lo[1] != 2 || buf[f_lo[1]] != 'D'
        || f_hi[2] - f_lo[2] != 2 || buf[f_lo[2]] != 'R') {
        return;
    }
    int dept = (int)buf[f_lo[1] + 1] - '0';
    int reg = (int)buf[f_lo[2] + 1] - '0';
    if (dept < 0 || dept >= N_DEPTS || reg < 0 || reg >= N_REGIONS
        || !is_valid_status(buf, f_lo[3], f_hi[3])) {
        return;
    }
    int64_t qty = 0;
    int64_t disc_bps = 0;
    double price = 0.0;
    double weight = 0.0;
    if (!parse_int_field(buf, f_lo[4], f_hi[4], &qty)
        || !parse_dec_field(buf, f_lo[5], f_hi[5], 0.01, &price)
        || !parse_int_field(buf, f_lo[6], f_hi[6], &disc_bps)
        || !parse_dec_field(buf, f_lo[7], f_hi[7], 0.001, &weight)) {
        return;
    }
    if (qty < 5 || disc_bps > 2000 || price < 15.0) {
        return;
    }
    int g = dept * N_REGIONS + reg;
    double gross = (double)qty * price;
    double net = gross * (1.0 - (double)disc_bps * 0.0001);
    double wnet = net * weight;
    st->total_matched += 1;
    if (st->grp_cnt[g] == 0) {
        st->grp_min_qty[g] = qty;
        st->grp_max_qty[g] = qty;
    } else {
        if (qty < st->grp_min_qty[g]) {
            st->grp_min_qty[g] = qty;
        }
        if (qty > st->grp_max_qty[g]) {
            st->grp_max_qty[g] = qty;
        }
    }
    st->grp_cnt[g] += 1;
    st->grp_qty[g] += qty;
    st->grp_gross[g] += gross;
    st->grp_net[g] += net;
    st->grp_wnet[g] += wnet;
    st->grp_wsum[g] += weight;
}

static void process_chunk(const uint8_t *buf, int len, uint8_t delim, AggState *st) {
    int line_lo = 0;
    for (int i = 0; i < len; i++) {
        if (buf[i] == '\n') {
            process_record(buf, line_lo, i, delim, st);
            line_lo = i + 1;
        }
    }
    if (line_lo < len) {
        process_record(buf, line_lo, len, delim, st);
    }
}

static int parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t a = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)s[i] - '0';
        if (d < 0 || d > 9 || a > 1000000) {
            return 0;
        }
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? (int)a : 0;
}

static int parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0) {
            int v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_chunks = N_CHUNKS_BASE * scale;
    uint8_t *buf = (uint8_t *)malloc((size_t)BUF_CAP);
    if (buf == NULL) {
        return 1;
    }
    AggState st;
    memset(&st, 0, sizeof(st));
    int64_t seed = SEED_INIT;
    for (int c = 0; c < total_chunks; c++) {
        uint8_t delim = ((c & 1) == 0) ? (uint8_t)',' : (uint8_t)'|';
        int len = generate_chunk(buf, c, delim, &seed);
        process_chunk(buf, len, delim, &st);
    }
    Hash64 h = {3421674724U, 2216829733U};
    int active_groups = 0;
    int top_group = 0;
    double top_net = -1.0;
    int64_t total_qty = 0;
    double total_net = 0.0;
    double total_wnet = 0.0;
    for (int g = 0; g < N_GROUPS; g++) {
        double wavg = st.grp_wsum[g] > 0.0 ? (st.grp_wnet[g] / st.grp_wsum[g]) : 0.0;
        if (st.grp_cnt[g] > 0) {
            active_groups++;
            if (st.grp_net[g] > top_net) {
                top_net = st.grp_net[g];
                top_group = g;
            }
        }
        total_qty += st.grp_qty[g];
        total_net += st.grp_net[g];
        total_wnet += st.grp_wnet[g];
        h = fnv64_i64(fnv64_i64(h, st.grp_cnt[g]), st.grp_qty[g]);
        h = fnv64_i64(fnv64_i64(h, st.grp_min_qty[g]), st.grp_max_qty[g]);
        h = fnv64_f64_bits(fnv64_f64_bits(h, st.grp_gross[g]), st.grp_net[g]);
        h = fnv64_f64_bits(fnv64_f64_bits(h, st.grp_wnet[g]), wavg);
    }
    h = fnv64_i64(fnv64_i64(h, st.total_records), st.total_fields);
    h = fnv64_i64(fnv64_i64(h, st.total_matched), total_qty);
    h = fnv64_i64(h, top_group);
    int64_t total_net_e2 = round_i64(total_net * 100.0);
    int64_t total_wnet_e2 = round_i64(total_wnet * 100.0);
    int ok = (st.total_records == (int64_t)total_chunks * RECS_PER_CHUNK)
          && (st.total_matched > 0) && (active_groups == N_GROUPS)
          && (total_net > 0.0) && (total_wnet > 0.0);
    printf(
        "coreutils_awk_field_sum scale=%d records=%lld fields=%lld matched=%lld groups=%d"
        " top_group=%d total_qty=%lld total_net_e2=%lld total_wnet_e2=%lld ok=%d"
        " checksum=%08x%08x\n",
        scale, (long long)st.total_records, (long long)st.total_fields,
        (long long)st.total_matched, active_groups, top_group, (long long)total_qty,
        (long long)total_net_e2, (long long)total_wnet_e2, ok ? 1 : 0, h.hi, h.lo
    );
    free(buf);
    return ok ? 0 : 1;
}
