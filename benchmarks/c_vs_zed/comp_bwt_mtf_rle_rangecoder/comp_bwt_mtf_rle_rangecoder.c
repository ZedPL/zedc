#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BLOCK_SIZE 32768
#define BLOCKS_PER_SCALE 48
#define ALPHABET_BWT 257
#define NSYM 258
#define RUNA 0
#define RUNB 1
#define SYM_EOB 257
#define MAX_TOTAL 16384u
#define RC_STEP 8u
#define RC_TOP 16777216u
#define RC_BOT 65536u
#define M32 4294967295u

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

static void iv_init(IntVec *v, int cap) {
    v->data = (int *)malloc((size_t)cap * sizeof(int));
    v->len = 0;
    v->cap = cap;
}

static void iv_push(IntVec *v, int x) {
    if (v->len >= v->cap) {
        int ncap = v->cap * 2;
        int *nd = (int *)realloc(v->data, (size_t)ncap * sizeof(int));
        v->data = nd;
        v->cap = ncap;
    }
    v->data[v->len++] = x;
}

static void iv_free(IntVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static inline uint32_t next_rng(uint32_t s) {
    return (uint32_t)(s * 1664525u + 1013904223u);
}

static inline uint64_t fnv_byte(uint64_t h, uint8_t b) {
    h ^= (uint64_t)b;
    return h * 1099511628211ULL;
}

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    h = fnv_byte(h, (uint8_t)(v & 255u));
    h = fnv_byte(h, (uint8_t)((v >> 8) & 255u));
    h = fnv_byte(h, (uint8_t)((v >> 16) & 255u));
    h = fnv_byte(h, (uint8_t)((v >> 24) & 255u));
    return h;
}

static int put_str(uint8_t *dst, int pos, const char *s) {
    for (int i = 0; s[i] != '\0' && pos < BLOCK_SIZE; i++) {
        dst[pos++] = (uint8_t)s[i];
    }
    return pos;
}

static int put_d2(uint8_t *dst, int pos, int v) {
    int x = v % 100;
    if (x < 0) x += 100;
    if (pos < BLOCK_SIZE) dst[pos++] = (uint8_t)(48 + x / 10);
    if (pos < BLOCK_SIZE) dst[pos++] = (uint8_t)(48 + (x % 10));
    return pos;
}

static void gen_mode0(uint8_t *dst, int blk, uint32_t rng) {
    int pos = 0;
    int rec = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        pos = put_str(dst, pos, "{\"svc\":\"bwt-node-");
        pos = put_d2(dst, pos, (int)((rng >> 16) & 15u));
        pos = put_str(dst, pos, "\",\"seq\":");
        pos = put_d2(dst, pos, (blk * 7 + rec) % 97);
        pos = put_str(dst, pos, ",\"us\":");
        pos = put_d2(dst, pos, (int)((rng >> 20) & 63u) + 12);
        if ((rng & 7u) != 0u) {
            pos = put_str(dst, pos, ",\"st\":\"OK\",\"az\":\"us-w");
        } else {
            pos = put_str(dst, pos, ",\"st\":\"RETRY\",\"az\":\"eu-c");
        }
        pos = put_d2(dst, pos, (int)((rng >> 12) & 7u));
        pos = put_str(dst, pos, "\"}\n");
        rec++;
    }
}

static void gen_mode1(uint8_t *dst, int blk, uint32_t rng) {
    static const char *const ops[4] = {
        "  let acc = bitXor(state, mask) + ",
        "  let next = shr(acc * 2654435761, ",
        "  record { bucket=0x42, depth=",
        "  emit_range(low, range, sym=",
    };
    int pos = 0;
    int line = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        pos = put_str(dst, pos, ops[(rng >> 24) & 3u]);
        pos = put_d2(dst, pos, (blk * 11 + line) % 89);
        pos = put_str(dst, pos, ", tag=");
        pos = put_d2(dst, pos, (int)((rng >> 14) & 31u));
        pos = put_str(dst, pos, " };\n");
        line++;
    }
}

static void gen_mode2(uint8_t *dst, int blk, uint32_t rng) {
    static const uint8_t hdr[16] = {
        66, 90, 50, 82, 0, 16, 32, 48, 170, 85, 1, 2, 3, 4, 127, 128
    };
    int pos = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        uint32_t sel = (rng >> 20) & 7u;
        if (sel == 0u) {
            for (int i = 0; i < 16 && pos < BLOCK_SIZE; i++) {
                dst[pos++] = hdr[i];
            }
        } else if (sel < 4u) {
            int run = 8 + (int)((rng >> 12) & 31u);
            uint8_t val = (uint8_t)((rng & 1u) ? 0u : 255u);
            for (int i = 0; i < run && pos < BLOCK_SIZE; i++) {
                dst[pos++] = val;
            }
        } else {
            int motif_len = 4 + (int)((rng >> 16) & 7u);
            int copies = 3 + (int)((rng >> 10) & 7u);
            uint8_t motif[12];
            for (int j = 0; j < motif_len; j++) {
                rng = next_rng(rng);
                motif[j] = (uint8_t)(((rng >> 16) + (uint32_t)blk * 13u) & 255u);
            }
            for (int c = 0; c < copies && pos < BLOCK_SIZE; c++) {
                for (int j = 0; j < motif_len && pos < BLOCK_SIZE; j++) {
                    uint8_t b = motif[j];
                    if (c > 0 && j == 0 && ((c + blk) & 3) == 0) {
                        b = (uint8_t)(b ^ 1u);
                    }
                    dst[pos++] = b;
                }
            }
        }
    }
}

static void gen_mode3(uint8_t *dst, int blk, uint32_t rng) {
    static const char *const phrases[8] = {
        "burrows-wheeler-transform ",
        "move-to-front-coding ",
        "zero-run-bijective-rle ",
        "carryless-range-coder ",
        "induced-suffix-sorting ",
        "fenwick-adaptive-model ",
        "lossless-block-framing ",
        "bit-exact-roundtrip\n",
    };
    int pos = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        if (((rng >> 24) & 3u) != 0u) {
            pos = put_str(dst, pos, phrases[(rng >> 18) & 7u]);
        } else {
            int burst = 4 + (int)((rng >> 12) & 15u);
            for (int i = 0; i < burst && pos < BLOCK_SIZE; i++) {
                rng = next_rng(rng);
                dst[pos++] = (uint8_t)(((rng >> 16) + (uint32_t)blk * 29u) & 255u);
            }
        }
    }
}

static void generate_block(uint8_t *dst, int blk) {
    uint32_t seed = (2463534242u ^ ((uint32_t)(blk + 1) * 2654435761u)) & M32;
    int mode = blk & 3;
    if (mode == 0) {
        gen_mode0(dst, blk, seed);
    } else if (mode == 1) {
        gen_mode1(dst, blk, seed);
    } else if (mode == 2) {
        gen_mode2(dst, blk, seed);
    } else {
        gen_mode3(dst, blk, seed);
    }
}

static void get_buckets(const int *s, int *bkt, int n, int k, int end_flag) {
    for (int i = 0; i < k; i++) bkt[i] = 0;
    for (int i = 0; i < n; i++) bkt[s[i]]++;
    int sum = 0;
    for (int i = 0; i < k; i++) {
        int v = bkt[i];
        int nsum = sum + v;
        bkt[i] = end_flag ? nsum : sum;
        sum = nsum;
    }
}

static void induce_sort(const int *s, int *sa, const uint8_t *t, int *bkt, int n, int k) {
    get_buckets(s, bkt, n, k, 0);
    for (int i = 0; i < n; i++) {
        int j = sa[i] - 1;
        if (j >= 0 && t[j] == 0) {
            int c = s[j];
            sa[bkt[c]++] = j;
        }
    }
    get_buckets(s, bkt, n, k, 1);
    for (int i = n - 1; i >= 0; i--) {
        int j = sa[i] - 1;
        if (j >= 0 && t[j] == 1) {
            int c = s[j];
            sa[--bkt[c]] = j;
        }
    }
}

static int lms_equal(const int *s, const uint8_t *t, int n, int a, int b) {
    for (int off = 0; off < n; off++) {
        int pa = a + off;
        int pb = b + off;
        int lms_a = (pa > 0 && t[pa] == 1 && t[pa - 1] == 0);
        int lms_b = (pb > 0 && t[pb] == 1 && t[pb - 1] == 0);
        if (off > 0 && lms_a && lms_b) return 1;
        if (s[pa] != s[pb] || t[pa] != t[pb]) return 0;
        if (off > 0 && (lms_a || lms_b)) return 0;
    }
    return 1;
}

static int sais_rec(const int *s, int *sa, int n, int k) {
    uint8_t *t = (uint8_t *)malloc((size_t)n);
    int *bkt = (int *)malloc((size_t)k * sizeof(int));
    t[n - 1] = 1;
    for (int i = n - 2; i >= 0; i--) {
        if (s[i] < s[i + 1]) {
            t[i] = 1;
        } else if (s[i] > s[i + 1]) {
            t[i] = 0;
        } else {
            t[i] = t[i + 1];
        }
    }
    for (int i = 0; i < n; i++) sa[i] = -1;
    get_buckets(s, bkt, n, k, 1);
    for (int i = 1; i < n; i++) {
        if (t[i] == 1 && t[i - 1] == 0) {
            sa[--bkt[s[i]]] = i;
        }
    }
    induce_sort(s, sa, t, bkt, n, k);

    int n1 = 0;
    for (int i = 0; i < n; i++) {
        int p = sa[i];
        if (p > 0 && t[p] == 1 && t[p - 1] == 0) {
            sa[n1++] = p;
        }
    }
    for (int i = n1; i < n; i++) sa[i] = -1;
    int name = 0;
    int prev = -1;
    for (int i = 0; i < n1; i++) {
        int pos = sa[i];
        if (prev >= 0 && !lms_equal(s, t, n, prev, pos)) {
            name++;
        }
        sa[n1 + (pos >> 1)] = name;
        prev = pos;
    }
    int *s1 = (int *)malloc((size_t)n1 * sizeof(int));
    int j = 0;
    for (int i = n1; i < n; i++) {
        if (sa[i] >= 0) s1[j++] = sa[i];
    }

    int *sa1 = (int *)malloc((size_t)n1 * sizeof(int));
    int depth = 1;
    if (name + 1 < n1) {
        depth = 1 + sais_rec(s1, sa1, n1, name + 1);
    } else {
        for (int i = 0; i < n1; i++) sa1[s1[i]] = i;
    }

    j = 0;
    for (int i = 1; i < n; i++) {
        if (t[i] == 1 && t[i - 1] == 0) {
            s1[j++] = i;
        }
    }
    for (int i = 0; i < n1; i++) sa1[i] = s1[sa1[i]];
    for (int i = 0; i < n; i++) sa[i] = -1;
    get_buckets(s, bkt, n, k, 1);
    for (int i = n1 - 1; i >= 0; i--) {
        int pos = sa1[i];
        sa[--bkt[s[pos]]] = pos;
    }
    induce_sort(s, sa, t, bkt, n, k);

    free(sa1);
    free(s1);
    free(bkt);
    free(t);
    return depth;
}

static int bwt_forward(const uint8_t *raw, uint8_t *bwt, int *primary_out, int *runs_out) {
    int n = BLOCK_SIZE + 1;
    int *s = (int *)malloc((size_t)n * sizeof(int));
    int *sa = (int *)malloc((size_t)n * sizeof(int));
    for (int i = 0; i < BLOCK_SIZE; i++) s[i] = (int)raw[i] + 1;
    s[BLOCK_SIZE] = 0;
    int depth = sais_rec(s, sa, n, ALPHABET_BWT);

    int out = 0;
    int primary = 0;
    for (int i = 0; i < n; i++) {
        int pos = sa[i];
        if (pos == 0) {
            primary = i;
        } else {
            bwt[out++] = raw[pos - 1];
        }
    }
    int runs = 0;
    for (int i = 0; i < BLOCK_SIZE; i++) {
        if (i == 0 || bwt[i] != bwt[i - 1]) runs++;
    }
    *primary_out = primary;
    *runs_out = runs;
    free(sa);
    free(s);
    return depth;
}

static int bwt_inverse(const uint8_t *bwt, int primary, uint8_t *dec) {
    int cnt[256];
    for (int i = 0; i < 256; i++) cnt[i] = 0;
    for (int i = 0; i < BLOCK_SIZE; i++) cnt[bwt[i]]++;
    int c_tbl[256];
    int sum = 1;
    for (int i = 0; i < 256; i++) {
        c_tbl[i] = sum;
        sum += cnt[i];
    }
    int n = BLOCK_SIZE + 1;
    int *lf = (int *)malloc((size_t)n * sizeof(int));
    for (int i = 0; i < n; i++) {
        if (i == primary) {
            lf[i] = 0;
        } else {
            int j = (i < primary) ? i : (i - 1);
            uint8_t ch = bwt[j];
            lf[i] = c_tbl[ch]++;
        }
    }
    int row = 0;
    for (int k = BLOCK_SIZE - 1; k >= 0; k--) {
        int j = (row < primary) ? row : (row - 1);
        dec[k] = bwt[j];
        row = lf[row];
    }
    free(lf);
    return (row == primary) ? 1 : 0;
}

static int mtf_encode(const uint8_t *bwt, uint8_t *mtf) {
    uint8_t tbl[256];
    for (int i = 0; i < 256; i++) tbl[i] = (uint8_t)i;
    int zeros = 0;
    for (int i = 0; i < BLOCK_SIZE; i++) {
        uint8_t ch = bwt[i];
        int pos = 0;
        while (tbl[pos] != ch) pos++;
        mtf[i] = (uint8_t)pos;
        if (pos == 0) {
            zeros++;
        } else {
            for (int k = pos; k > 0; k--) tbl[k] = tbl[k - 1];
            tbl[0] = ch;
        }
    }
    return zeros;
}

static void mtf_decode(const uint8_t *mtf, uint8_t *bwt) {
    uint8_t tbl[256];
    for (int i = 0; i < 256; i++) tbl[i] = (uint8_t)i;
    for (int i = 0; i < BLOCK_SIZE; i++) {
        int pos = (int)mtf[i];
        uint8_t ch = tbl[pos];
        bwt[i] = ch;
        if (pos > 0) {
            for (int k = pos; k > 0; k--) tbl[k] = tbl[k - 1];
            tbl[0] = ch;
        }
    }
}

static void rle_encode(const uint8_t *mtf, IntVec *syms) {
    int zrun = 0;
    for (int i = 0; i < BLOCK_SIZE; i++) {
        int v = (int)mtf[i];
        if (v == 0) {
            zrun++;
        } else {
            while (zrun > 0) {
                if (zrun & 1) {
                    iv_push(syms, RUNA);
                    zrun = (zrun - 1) >> 1;
                } else {
                    iv_push(syms, RUNB);
                    zrun = (zrun - 2) >> 1;
                }
            }
            iv_push(syms, v + 1);
        }
    }
    while (zrun > 0) {
        if (zrun & 1) {
            iv_push(syms, RUNA);
            zrun = (zrun - 1) >> 1;
        } else {
            iv_push(syms, RUNB);
            zrun = (zrun - 2) >> 1;
        }
    }
    iv_push(syms, SYM_EOB);
}

static int rle_decode(const IntVec *syms, uint8_t *mtf) {
    int out = 0;
    int i = 0;
    while (i < syms->len) {
        int sym = syms->data[i];
        if (sym == SYM_EOB) break;
        if (sym == RUNA || sym == RUNB) {
            int run = 0;
            int weight = 1;
            while (i < syms->len && (syms->data[i] == RUNA || syms->data[i] == RUNB)) {
                run += (syms->data[i] == RUNA ? 1 : 2) * weight;
                weight <<= 1;
                i++;
            }
            for (int k = 0; k < run && out < BLOCK_SIZE; k++) {
                mtf[out++] = 0;
            }
        } else {
            if (out < BLOCK_SIZE) mtf[out++] = (uint8_t)(sym - 1);
            i++;
        }
    }
    return out;
}

static void bit_add(uint32_t *bit, int idx, uint32_t delta) {
    for (int i = idx; i <= NSYM; i += i & (-i)) {
        bit[i] += delta;
    }
}

static uint32_t bit_sum(const uint32_t *bit, int cnt) {
    uint32_t s = 0;
    for (int i = cnt; i > 0; i -= i & (-i)) {
        s += bit[i];
    }
    return s;
}

static void model_init(uint32_t *freq, uint32_t *bit, uint32_t *total_out) {
    for (int i = 0; i <= NSYM; i++) bit[i] = 0;
    for (int i = 0; i < NSYM; i++) {
        freq[i] = 1u;
        bit_add(bit, i + 1, 1u);
    }
    *total_out = (uint32_t)NSYM;
}

static void model_rescale(uint32_t *freq, uint32_t *bit, uint32_t *total_out) {
    for (int i = 0; i <= NSYM; i++) bit[i] = 0;
    uint32_t tot = 0;
    for (int i = 0; i < NSYM; i++) {
        uint32_t nf = (freq[i] + 1u) >> 1;
        freq[i] = nf;
        tot += nf;
        bit_add(bit, i + 1, nf);
    }
    *total_out = tot;
}

static void range_encode(const IntVec *syms, int primary, IntVec *out) {
    iv_push(out, (primary >> 16) & 255);
    iv_push(out, (primary >> 8) & 255);
    iv_push(out, primary & 255);

    uint32_t freq[NSYM];
    uint32_t bit[NSYM + 1];
    uint32_t total = 0;
    model_init(freq, bit, &total);

    uint32_t low = 0u;
    uint32_t range = M32;

    for (int i = 0; i < syms->len; i++) {
        int sym = syms->data[i];
        uint32_t cum = bit_sum(bit, sym);
        uint32_t r = range / total;
        low = (uint32_t)(low + cum * r);
        range = freq[sym] * r;

        while (((low ^ (uint32_t)(low + range)) < RC_TOP) || (range < RC_BOT)) {
            if ((low ^ (uint32_t)(low + range)) >= RC_TOP) {
                range = (uint32_t)(0u - low) & (RC_BOT - 1u);
            }
            iv_push(out, (int)((low >> 24) & 255u));
            low <<= 8;
            range <<= 8;
        }

        freq[sym] += RC_STEP;
        total += RC_STEP;
        bit_add(bit, sym + 1, RC_STEP);
        if (total >= MAX_TOTAL) {
            model_rescale(freq, bit, &total);
        }
    }

    iv_push(out, (int)((low >> 24) & 255u));
    iv_push(out, (int)((low >> 16) & 255u));
    iv_push(out, (int)((low >> 8) & 255u));
    iv_push(out, (int)(low & 255u));
}

static int range_decode(const IntVec *comp, IntVec *syms) {
    int primary = (comp->data[0] << 16) | (comp->data[1] << 8) | comp->data[2];
    int pos = 3;

    uint32_t freq[NSYM];
    uint32_t bit[NSYM + 1];
    uint32_t total = 0;
    model_init(freq, bit, &total);

    uint32_t low = 0u;
    uint32_t range = M32;
    uint32_t code = 0u;
    for (int i = 0; i < 4; i++) {
        uint32_t b = (pos < comp->len) ? (uint32_t)comp->data[pos++] : 0u;
        code = (code << 8) | b;
    }

    for (;;) {
        uint32_t r = range / total;
        uint32_t target = (uint32_t)(code - low) / r;
        if (target >= total) target = total - 1u;

        int idx = 0;
        uint32_t cum = 0u;
        for (int step = 256; step > 0; step >>= 1) {
            int nxt = idx + step;
            if (nxt <= NSYM && cum + bit[nxt] <= target) {
                idx = nxt;
                cum += bit[nxt];
            }
        }
        int sym = idx;
        iv_push(syms, sym);

        low = (uint32_t)(low + cum * r);
        range = freq[sym] * r;

        while (((low ^ (uint32_t)(low + range)) < RC_TOP) || (range < RC_BOT)) {
            if ((low ^ (uint32_t)(low + range)) >= RC_TOP) {
                range = (uint32_t)(0u - low) & (RC_BOT - 1u);
            }
            uint32_t b = (pos < comp->len) ? (uint32_t)comp->data[pos++] : 0u;
            code = (code << 8) | b;
            low <<= 8;
            range <<= 8;
        }

        if (sym == SYM_EOB) break;

        freq[sym] += RC_STEP;
        total += RC_STEP;
        bit_add(bit, sym + 1, RC_STEP);
        if (total >= MAX_TOTAL) {
            model_rescale(freq, bit, &total);
        }
    }
    return primary;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') return def_val;
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_blocks = scale * BLOCKS_PER_SCALE;

    uint8_t *raw = (uint8_t *)malloc(BLOCK_SIZE);
    uint8_t *bwt = (uint8_t *)malloc(BLOCK_SIZE);
    uint8_t *mtf = (uint8_t *)malloc(BLOCK_SIZE);
    uint8_t *dec_mtf = (uint8_t *)malloc(BLOCK_SIZE);
    uint8_t *dec_bwt = (uint8_t *)malloc(BLOCK_SIZE);
    uint8_t *dec_raw = (uint8_t *)malloc(BLOCK_SIZE);

    int64_t raw_bytes = 0;
    int64_t comp_bytes = 0;
    int64_t bwt_runs = 0;
    int64_t mtf_zeros = 0;
    int64_t rle_syms = 0;
    int max_depth = 0;
    int blocks_ok = 0;
    uint64_t raw_fnv = 14695981039346656037ULL;
    uint64_t comp_fnv = 14695981039346656037ULL;

    for (int blk = 0; blk < total_blocks; blk++) {
        generate_block(raw, blk);

        int primary = 0;
        int runs = 0;
        int depth = bwt_forward(raw, bwt, &primary, &runs);
        if (depth > max_depth) max_depth = depth;

        int zeros = mtf_encode(bwt, mtf);

        IntVec syms;
        iv_init(&syms, BLOCK_SIZE + 64);
        rle_encode(mtf, &syms);

        IntVec comp;
        iv_init(&comp, BLOCK_SIZE + 64);
        range_encode(&syms, primary, &comp);

        IntVec dec_syms;
        iv_init(&dec_syms, BLOCK_SIZE + 64);
        int dec_primary = range_decode(&comp, &dec_syms);

        int dec_mtf_len = rle_decode(&dec_syms, dec_mtf);
        mtf_decode(dec_mtf, dec_bwt);
        int lf_ok = bwt_inverse(dec_bwt, dec_primary, dec_raw);

        int eq = (dec_primary == primary && dec_syms.len == syms.len &&
                  dec_mtf_len == BLOCK_SIZE && lf_ok == 1);
        if (eq) {
            for (int i = 0; i < BLOCK_SIZE; i++) {
                if (raw[i] != dec_raw[i]) {
                    eq = 0;
                    break;
                }
            }
        }
        if (eq) blocks_ok++;

        raw_bytes += BLOCK_SIZE;
        comp_bytes += comp.len;
        bwt_runs += runs;
        mtf_zeros += zeros;
        rle_syms += syms.len;

        for (int i = 0; i < BLOCK_SIZE; i++) {
            raw_fnv = fnv_byte(raw_fnv, dec_raw[i]);
        }
        comp_fnv = fnv_u32(comp_fnv, (uint32_t)comp.len);
        for (int i = 0; i < comp.len; i++) {
            comp_fnv = fnv_byte(comp_fnv, (uint8_t)(comp.data[i] & 255));
        }

        iv_free(&dec_syms);
        iv_free(&comp);
        iv_free(&syms);
    }

    int rt_match = (blocks_ok == total_blocks) ? 1 : 0;
    printf("comp_bwt_mtf_rle_rangecoder scale=%d blocks=%d block_size=%d raw_bytes=%lld comp_bytes=%lld\n",
           scale, total_blocks, BLOCK_SIZE, (long long)raw_bytes, (long long)comp_bytes);
    printf("result bwt_runs=%lld mtf_zeros=%lld rle_syms=%lld sais_depth=%d blocks_ok=%d rt_match=%d raw_fnv64=%016llx comp_fnv64=%016llx\n",
           (long long)bwt_runs, (long long)mtf_zeros, (long long)rle_syms, max_depth, blocks_ok,
           rt_match, (unsigned long long)raw_fnv, (unsigned long long)comp_fnv);

    free(dec_raw);
    free(dec_bwt);
    free(dec_mtf);
    free(mtf);
    free(bwt);
    free(raw);
    return rt_match ? 0 : 1;
}
