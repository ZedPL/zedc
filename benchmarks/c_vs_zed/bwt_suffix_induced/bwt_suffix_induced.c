/*
 * BWT + SA-IS (Induced-Bucket Suffix Array) + MTF + Bijective RLE0 Round-Trip Codec Benchmark.
 * Clean C99 reference implementation, bit-identical to bwt_suffix_induced.zed.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BLOCK_LEN 16384
#define FNV64_OFFSET 14695981039346656037ULL
#define FNV64_PRIME 1099511628211ULL

static uint32_t xs32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static uint64_t fnv_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 255U)) * FNV64_PRIME;
}

static uint64_t fnv_slice(uint64_t h, const int32_t *buf, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv_byte(h, (uint32_t)buf[i]);
    }
    return h;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    h = fnv_byte(h, v & 255U);
    h = fnv_byte(h, (v >> 8) & 255U);
    h = fnv_byte(h, (v >> 16) & 255U);
    h = fnv_byte(h, (v >> 24) & 255U);
    return h;
}

static void gen_block(int32_t *out, int blk) {
    int kind = blk & 3;
    uint32_t st = (uint32_t)(0x9E3779B9U ^ ((uint32_t)(blk + 1) * 0x85EBCA6BU));
    if (st == 0U) {
        st = 1U;
    }
    if (kind == 0) {
        static const char *const phrases[4] = {
            "{\"svc\":\"bwt-sais\",\"ok\":true,\"id\":",
            ",\"lat_us\":142,\"zone\":\"us-west-2\"}\n",
            "{\"svc\":\"bwt-sais\",\"ok\":false,\"id\":",
            ",\"lat_us\":895,\"zone\":\"eu-west-1\"}\n"
        };
        int pos = 0;
        int seq = blk * 17;
        while (pos < BLOCK_LEN) {
            st = xs32(st);
            int p = (int)(st & 3U);
            const char *s = phrases[p];
            for (int k = 0; s[k] != '\0' && pos < BLOCK_LEN; k++) {
                out[pos++] = (int32_t)(unsigned char)s[k];
            }
            if ((p & 1) == 0 && pos < BLOCK_LEN) {
                int v = (seq * 31 + (int)(st >> 8)) & 1023;
                int d2 = (v / 100) % 10;
                int d1 = (v / 10) % 10;
                int d0 = v % 10;
                if (pos < BLOCK_LEN) out[pos++] = 48 + d2;
                if (pos < BLOCK_LEN) out[pos++] = 48 + d1;
                if (pos < BLOCK_LEN) out[pos++] = 48 + d0;
                seq++;
            }
        }
    } else if (kind == 1) {
        static const int32_t dna[4] = {65, 67, 71, 84};
        static const int32_t motif[16] = {
            65, 67, 71, 84, 65, 65, 67, 84, 71, 71, 65, 84, 67, 65, 71, 84
        };
        for (int i = 0; i < BLOCK_LEN; i++) {
            st = xs32(st);
            if ((st & 15U) == 0U) {
                out[i] = dna[(st >> 4) & 3U];
            } else {
                out[i] = motif[(i + (i / 64) * 3 + blk) & 15];
            }
        }
    } else if (kind == 2) {
        for (int i = 0; i < BLOCK_LEN; i++) {
            int x = i + blk * 7;
            int p = 0;
            int t = x;
            while (t > 0) {
                p ^= (t & 1);
                t >>= 1;
            }
            st = xs32(st);
            if ((st & 63U) == 0U) {
                out[i] = 97 + (int)((st >> 6) & 7U);
            } else {
                out[i] = p == 0 ? 97 : 98;
            }
        }
    } else {
        static const char *const toks[8] = {
            "local ", "loop ", "while ", "initial ", "bitAnd(", "shr(", " + 1", ");\n"
        };
        int pos = 0;
        while (pos < BLOCK_LEN) {
            st = xs32(st);
            int idx = (int)(st & 7U);
            const char *s = toks[idx];
            for (int k = 0; s[k] != '\0' && pos < BLOCK_LEN; k++) {
                out[pos++] = (int32_t)(unsigned char)s[k];
            }
            if ((st & 24U) == 0U && pos < BLOCK_LEN) {
                out[pos++] = 97 + (int)((st >> 8) & 15U);
            }
        }
    }
}

static int is_lms(const int32_t *t, int i) {
    return i > 0 && t[i] == 1 && t[i - 1] == 0;
}

static int lms_equal(const int32_t *s, const int32_t *t, int n, int a, int b) {
    if (a == n && b == n) return 1;
    if (a == n || b == n) return 0;
    for (int d = 0;; d++) {
        if (s[a + d] != s[b + d] || t[a + d] != t[b + d]) {
            return 0;
        }
        if (d > 0 && (is_lms(t, a + d) || is_lms(t, b + d))) {
            return is_lms(t, a + d) && is_lms(t, b + d);
        }
    }
}

static void induce_sort(
    const int32_t *s, int32_t *sa, const int32_t *t, const int32_t *cnt, int n, int k_alpha
) {
    int32_t *bkt = (int32_t *)malloc((size_t)k_alpha * sizeof(int32_t));
    int32_t sum = 0;
    for (int c = 0; c < k_alpha; c++) {
        bkt[c] = sum;
        sum += cnt[c];
    }
    for (int i = 0; i <= n; i++) {
        int j = sa[i] - 1;
        if (j >= 0 && t[j] == 0) {
            int c = s[j];
            sa[bkt[c]++] = j;
        }
    }
    sum = 0;
    for (int c = 0; c < k_alpha; c++) {
        sum += cnt[c];
        bkt[c] = sum - 1;
    }
    for (int i = n; i >= 0; i--) {
        int j = sa[i] - 1;
        if (j >= 0 && t[j] == 1) {
            int c = s[j];
            sa[bkt[c]--] = j;
        }
    }
    free(bkt);
}

static void sa_is(const int32_t *s, int32_t *sa, int n, int k_alpha, int *rec_calls) {
    if (n == 0) {
        sa[0] = 0;
        return;
    }
    if (n == 1) {
        sa[0] = 1;
        sa[1] = 0;
        return;
    }
    int32_t *t = (int32_t *)malloc((size_t)(n + 1) * sizeof(int32_t));
    int32_t *cnt = (int32_t *)calloc((size_t)k_alpha, sizeof(int32_t));
    int32_t *bkt = (int32_t *)malloc((size_t)k_alpha * sizeof(int32_t));

    t[n] = 1;
    for (int i = n - 1; i >= 0; i--) {
        t[i] = (s[i] < s[i + 1] || (s[i] == s[i + 1] && t[i + 1] == 1)) ? 1 : 0;
    }
    for (int i = 0; i <= n; i++) {
        cnt[s[i]]++;
        sa[i] = -1;
    }
    int32_t sum = 0;
    for (int c = 0; c < k_alpha; c++) {
        sum += cnt[c];
        bkt[c] = sum - 1;
    }
    for (int i = 1; i <= n; i++) {
        if (is_lms(t, i)) {
            sa[bkt[s[i]]--] = i;
        }
    }
    induce_sort(s, sa, t, cnt, n, k_alpha);

    int32_t *names = (int32_t *)malloc((size_t)(n + 1) * sizeof(int32_t));
    for (int i = 0; i <= n; i++) {
        names[i] = -1;
    }
    int lms_cnt = 0;
    int prev = -1;
    int cur_name = 0;
    for (int i = 0; i <= n; i++) {
        int pos = sa[i];
        if (is_lms(t, pos)) {
            if (prev != -1 && !lms_equal(s, t, n, prev, pos)) {
                cur_name++;
            }
            names[pos] = cur_name;
            prev = pos;
            lms_cnt++;
        }
    }

    int32_t *s1 = (int32_t *)malloc((size_t)lms_cnt * sizeof(int32_t));
    int32_t *lms_pos = (int32_t *)malloc((size_t)lms_cnt * sizeof(int32_t));
    int m = 0;
    for (int i = 0; i <= n; i++) {
        if (names[i] >= 0) {
            s1[m] = names[i];
            lms_pos[m] = i;
            m++;
        }
    }
    free(names);

    int32_t *sa1 = (int32_t *)malloc((size_t)lms_cnt * sizeof(int32_t));
    if (cur_name + 1 < lms_cnt) {
        (*rec_calls)++;
        sa_is(s1, sa1, lms_cnt - 1, cur_name + 1, rec_calls);
    } else {
        for (int i = 0; i < lms_cnt; i++) {
            sa1[s1[i]] = i;
        }
    }
    free(s1);

    for (int i = 0; i <= n; i++) {
        sa[i] = -1;
    }
    sum = 0;
    for (int c = 0; c < k_alpha; c++) {
        sum += cnt[c];
        bkt[c] = sum - 1;
    }
    for (int k = lms_cnt - 1; k >= 0; k--) {
        int p = lms_pos[sa1[k]];
        sa[bkt[s[p]]--] = p;
    }
    induce_sort(s, sa, t, cnt, n, k_alpha);

    free(sa1);
    free(lms_pos);
    free(bkt);
    free(cnt);
    free(t);
}

static int bwt_forward(const int32_t *orig, const int32_t *sa, int32_t *bwt, int n) {
    int prim = 0;
    int out_i = 0;
    for (int i = 0; i <= n; i++) {
        int p = sa[i];
        if (p == 0) {
            prim = i;
        } else {
            bwt[out_i++] = orig[p - 1];
        }
    }
    return prim;
}

static void bwt_inverse(const int32_t *bwt, int prim, int32_t *dec, int n) {
    int32_t cnt[256];
    int32_t base[256];
    memset(cnt, 0, sizeof(cnt));
    for (int i = 0; i < n; i++) {
        cnt[bwt[i]]++;
    }
    int sum = 1;
    for (int c = 0; c < 256; c++) {
        base[c] = sum;
        sum += cnt[c];
    }
    int32_t *lf = (int32_t *)malloc((size_t)(n + 1) * sizeof(int32_t));
    for (int i = 0; i <= n; i++) {
        if (i == prim) {
            lf[i] = 0;
        } else {
            int bi = i < prim ? i : i - 1;
            int c = bwt[bi];
            lf[i] = base[c]++;
        }
    }
    int row = 0;
    for (int k = n - 1; k >= 0; k--) {
        int bi = row < prim ? row : row - 1;
        dec[k] = bwt[bi];
        row = lf[row];
    }
    free(lf);
}

static void mtf_encode(const int32_t *in, int32_t *out, int n) {
    int32_t sym[256];
    for (int i = 0; i < 256; i++) sym[i] = i;
    for (int i = 0; i < n; i++) {
        int c = in[i];
        int idx = 0;
        while (sym[idx] != c) idx++;
        out[i] = idx;
        for (int j = idx; j > 0; j--) sym[j] = sym[j - 1];
        sym[0] = c;
    }
}

static void mtf_decode(const int32_t *in, int32_t *out, int n) {
    int32_t sym[256];
    for (int i = 0; i < 256; i++) sym[i] = i;
    for (int i = 0; i < n; i++) {
        int idx = in[i];
        int c = sym[idx];
        out[i] = c;
        for (int j = idx; j > 0; j--) sym[j] = sym[j - 1];
        sym[0] = c;
    }
}

static int rle0_encode(const int32_t *mtf, int n, int32_t *out) {
    int w = 0;
    int run = 0;
    for (int i = 0; i < n; i++) {
        int v = mtf[i];
        if (v == 0) {
            run++;
        } else {
            while (run > 0) {
                if ((run & 1) == 1) {
                    out[w++] = 0;
                    run = (run - 1) >> 1;
                } else {
                    out[w++] = 1;
                    run = (run - 2) >> 1;
                }
            }
            if (v <= 253) {
                out[w++] = v + 1;
            } else {
                out[w++] = 255;
                out[w++] = v - 254;
            }
        }
    }
    while (run > 0) {
        if ((run & 1) == 1) {
            out[w++] = 0;
            run = (run - 1) >> 1;
        } else {
            out[w++] = 1;
            run = (run - 2) >> 1;
        }
    }
    return w;
}

static int rle0_decode(const int32_t *comp, int clen, int32_t *mtf_out) {
    int r = 0;
    int w = 0;
    while (r < clen) {
        int b = comp[r];
        if (b <= 1) {
            int run = 0;
            int weight = 1;
            while (r < clen && comp[r] <= 1) {
                run += (comp[r] + 1) * weight;
                weight <<= 1;
                r++;
            }
            for (int k = 0; k < run; k++) {
                mtf_out[w++] = 0;
            }
        } else if (b <= 254) {
            mtf_out[w++] = b - 1;
            r++;
        } else {
            int e = comp[r + 1];
            mtf_out[w++] = 254 + e;
            r += 2;
        }
    }
    return w;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0 && v <= 1000000) {
            scale = v;
        }
    }
    int blocks = 4 * scale;
    int32_t *orig = (int32_t *)malloc((size_t)BLOCK_LEN * sizeof(int32_t));
    int32_t *s_in = (int32_t *)malloc((size_t)(BLOCK_LEN + 1) * sizeof(int32_t));
    int32_t *sa = (int32_t *)malloc((size_t)(BLOCK_LEN + 1) * sizeof(int32_t));
    int32_t *bwt = (int32_t *)malloc((size_t)BLOCK_LEN * sizeof(int32_t));
    int32_t *mtf = (int32_t *)malloc((size_t)BLOCK_LEN * sizeof(int32_t));
    int32_t *comp = (int32_t *)malloc((size_t)(BLOCK_LEN * 2 + 16) * sizeof(int32_t));
    int32_t *mtf_dec = (int32_t *)malloc((size_t)BLOCK_LEN * sizeof(int32_t));
    int32_t *bwt_dec = (int32_t *)malloc((size_t)BLOCK_LEN * sizeof(int32_t));
    int32_t *dec = (int32_t *)malloc((size_t)BLOCK_LEN * sizeof(int32_t));

    int64_t comp_bytes = 0;
    int64_t prim_sum = 0;
    int64_t mismatches = 0;
    int rec_calls = 0;
    uint64_t chk = FNV64_OFFSET;

    for (int blk = 0; blk < blocks; blk++) {
        gen_block(orig, blk);
        for (int i = 0; i < BLOCK_LEN; i++) {
            s_in[i] = orig[i] + 1;
        }
        s_in[BLOCK_LEN] = 0;
        sa_is(s_in, sa, BLOCK_LEN, 257, &rec_calls);
        int prim = bwt_forward(orig, sa, bwt, BLOCK_LEN);
        mtf_encode(bwt, mtf, BLOCK_LEN);
        int clen = rle0_encode(mtf, BLOCK_LEN, comp);
        int dlen = rle0_decode(comp, clen, mtf_dec);
        mtf_decode(mtf_dec, bwt_dec, BLOCK_LEN);
        bwt_inverse(bwt_dec, prim, dec, BLOCK_LEN);

        if (dlen != BLOCK_LEN) {
            mismatches += BLOCK_LEN;
        } else {
            for (int i = 0; i < BLOCK_LEN; i++) {
                if (orig[i] != dec[i]) mismatches++;
            }
        }
        comp_bytes += clen;
        prim_sum += prim;
        chk = fnv_u32(chk, (uint32_t)prim);
        chk = fnv_u32(chk, (uint32_t)clen);
        chk = fnv_slice(chk, comp, clen);
        chk = fnv_slice(chk, dec, BLOCK_LEN);
    }

    int64_t raw_bytes = (int64_t)blocks * BLOCK_LEN;
    printf("bwt_suffix_induced scale=%d blocks=%d block_len=%d raw_bytes=%lld\n",
           scale, blocks, BLOCK_LEN, (long long)raw_bytes);
    printf("result comp_bytes=%lld prim_sum=%lld sa_rec_calls=%d mismatches=%lld fnv1a64=%016llx\n",
           (long long)comp_bytes, (long long)prim_sum, rec_calls, (long long)mismatches,
           (unsigned long long)chk);

    free(orig);
    free(s_in);
    free(sa);
    free(bwt);
    free(mtf);
    free(comp);
    free(mtf_dec);
    free(bwt_dec);
    free(dec);
    return mismatches == 0 ? 0 : 1;
}
