#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BASE_BLOCKS 32
#define BLOCK_SIZE 16384
#define M32 0xFFFFFFFFULL

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static Fnv64 fnv_init(void) {
    Fnv64 h = {3421674724U, 2216829733U};
    return h;
}

static Fnv64 fnv_byte(Fnv64 h, int b) {
    uint64_t x = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t prod = x * 435ULL;
    uint64_t hi = (((uint64_t)h.hi * 435ULL) + (prod >> 32) + ((x & 16777215ULL) << 8)) & M32;
    Fnv64 out = {(uint32_t)hi, (uint32_t)(prod & M32)};
    return out;
}

static uint32_t next_rng(uint32_t s) {
    return (uint32_t)((((uint64_t)s * 1664525ULL) + 1013904223ULL) & M32);
}

static void push_cstr(int *dst, int *len, int cap, const char *s) {
    for (int i = 0; s[i] != '\0' && *len < cap; i++) {
        dst[(*len)++] = (int)(unsigned char)s[i];
    }
}

static void gen_block(int blk, int *out) {
    static const char *const json_keys[8] = {
        "{\"id\":", ",\"svc\":\"bwt-node-", "\",\"lvl\":\"INFO\",\"msg\":\"",
        "\",\"lat_us\":", ",\"ok\":true,\"tag\":\"", "\",\"seq\":",
        ",\"region\":\"us-west-2\",\"zone\":\"", "\"}\n"
    };
    static const char *const code_toks[8] = {
        "local step(x: int) -> int { ", "if x < limit { ", "acc' = acc + x; ",
        "} else { ", "return acc; ", "while i < xs.len; ", "bwt_idx = lf[idx]; ",
        "}\n"
    };
    static const char dna_bases[4] = {'A', 'C', 'G', 'T'};

    uint32_t rng = (uint32_t)((((uint64_t)(blk + 1) * 2654435761ULL) ^ 0x9E3779B9ULL) & M32);
    int regime = blk & 3;
    int len = 0;

    if (regime == 0) {
        int rec = 0;
        while (len < BLOCK_SIZE) {
            push_cstr(out, &len, BLOCK_SIZE, json_keys[0]);
            rng = next_rng(rng);
            int idv = (int)((rng >> 16) % 900U) + 100;
            if (len < BLOCK_SIZE) out[len++] = 48 + (idv / 100);
            if (len < BLOCK_SIZE) out[len++] = 48 + ((idv / 10) % 10);
            if (len < BLOCK_SIZE) out[len++] = 48 + (idv % 10);
            push_cstr(out, &len, BLOCK_SIZE, json_keys[1]);
            if (len < BLOCK_SIZE) out[len++] = 48 + (rec & 7);
            push_cstr(out, &len, BLOCK_SIZE, json_keys[2]);
            rng = next_rng(rng);
            int mlen = 6 + (int)((rng >> 20) & 7U);
            for (int k = 0; k < mlen && len < BLOCK_SIZE; k++) {
                out[len++] = 97 + ((rec + k * 3 + (int)((rng >> 12) & 3U)) % 12);
            }
            push_cstr(out, &len, BLOCK_SIZE, json_keys[3]);
            if (len < BLOCK_SIZE) out[len++] = 48 + ((rec * 7) % 10);
            if (len < BLOCK_SIZE) out[len++] = 48 + ((rec * 3 + 2) % 10);
            push_cstr(out, &len, BLOCK_SIZE, json_keys[4]);
            if (len < BLOCK_SIZE) out[len++] = 65 + (rec & 3);
            push_cstr(out, &len, BLOCK_SIZE, json_keys[5]);
            if (len < BLOCK_SIZE) out[len++] = 48 + (rec % 10);
            push_cstr(out, &len, BLOCK_SIZE, json_keys[6]);
            if (len < BLOCK_SIZE) out[len++] = 97 + (rec & 3);
            push_cstr(out, &len, BLOCK_SIZE, json_keys[7]);
            rec++;
        }
    } else if (regime == 1) {
        int line_no = 0;
        while (len < BLOCK_SIZE) {
            rng = next_rng(rng);
            int t0 = (int)((rng >> 16) & 7U);
            push_cstr(out, &len, BLOCK_SIZE, code_toks[t0]);
            if ((line_no & 3) == 0) {
                push_cstr(out, &len, BLOCK_SIZE, code_toks[(t0 + 1) & 7]);
            }
            line_no++;
        }
    } else if (regime == 2) {
        int motif[16] = {
            'A', 'C', 'G', 'T', 'A', 'A', 'T', 'G',
            'C', 'C', 'G', 'A', 'T', 'T', 'A', 'C'
        };
        int pos = 0;
        while (len < BLOCK_SIZE) {
            rng = next_rng(rng);
            if (((rng >> 24) & 15U) < 11U) {
                out[len++] = motif[pos & 15];
            } else {
                out[len++] = (int)(unsigned char)dna_bases[(rng >> 16) & 3U];
            }
            pos++;
        }
    } else {
        int run_val = (blk * 17 + 33) & 255;
        while (len < BLOCK_SIZE) {
            rng = next_rng(rng);
            int mode = (int)((rng >> 24) & 3U);
            if (mode == 0) {
                int rlen = 4 + (int)((rng >> 16) & 31U);
                for (int k = 0; k < rlen && len < BLOCK_SIZE; k++) {
                    out[len++] = run_val;
                }
                run_val = (run_val + 13) & 255;
            } else if (mode == 1) {
                int step = 1 + (int)((rng >> 18) & 7U);
                int rlen = 8 + (int)((rng >> 12) & 15U);
                for (int k = 0; k < rlen && len < BLOCK_SIZE; k++) {
                    out[len++] = (run_val + k * step) & 255;
                }
            } else {
                int rlen = 6 + (int)((rng >> 16) & 15U);
                for (int k = 0; k < rlen && len < BLOCK_SIZE; k++) {
                    rng = next_rng(rng);
                    out[len++] = (int)((rng >> 20) & 63U) + 32;
                }
            }
        }
    }
}

static int is_lms(const int *t, int i) {
    return i > 0 && t[i] == 1 && t[i - 1] == 0;
}

static void bucket_heads(const int *cnt, int alpha, int *bkt) {
    int sum = 0;
    for (int c = 0; c < alpha; c++) {
        bkt[c] = sum;
        sum += cnt[c];
    }
}

static void bucket_tails(const int *cnt, int alpha, int *bkt) {
    int sum = 0;
    for (int c = 0; c < alpha; c++) {
        sum += cnt[c];
        bkt[c] = sum - 1;
    }
}

static void induce_sort(
    const int *s, const int *t, const int *cnt, int n, int alpha, int *sa, int *bkt
) {
    bucket_heads(cnt, alpha, bkt);
    for (int i = 0; i < n; i++) {
        int j = sa[i] - 1;
        if (j >= 0 && t[j] == 0) {
            int c = s[j];
            sa[bkt[c]++] = j;
        }
    }
    bucket_tails(cnt, alpha, bkt);
    for (int i = n - 1; i >= 0; i--) {
        int j = sa[i] - 1;
        if (j >= 0 && t[j] == 1) {
            int c = s[j];
            sa[bkt[c]--] = j;
        }
    }
}

static int lms_equal(const int *s, const int *t, int n, int a, int b) {
    int d = 0;
    while (1) {
        if (a + d >= n || b + d >= n) return 0;
        if (s[a + d] != s[b + d] || t[a + d] != t[b + d]) return 0;
        if (d > 0) {
            int la = is_lms(t, a + d);
            int lb = is_lms(t, b + d);
            if (la || lb) return la && lb;
        }
        d++;
    }
}

static int sais_rec(const int *s, int n, int alpha, int *sa) {
    int *t = (int *)malloc((size_t)n * sizeof(int));
    int *cnt = (int *)calloc((size_t)alpha, sizeof(int));
    int *bkt = (int *)malloc((size_t)alpha * sizeof(int));
    int *names = (int *)malloc((size_t)n * sizeof(int));
    if (!t || !cnt || !bkt || !names) {
        free(t);
        free(cnt);
        free(bkt);
        free(names);
        return -1;
    }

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

    for (int i = 0; i < n; i++) {
        cnt[s[i]]++;
        sa[i] = -1;
        names[i] = -1;
    }

    bucket_tails(cnt, alpha, bkt);
    for (int i = 1; i < n; i++) {
        if (is_lms(t, i)) {
            int c = s[i];
            sa[bkt[c]--] = i;
        }
    }

    induce_sort(s, t, cnt, n, alpha, sa, bkt);

    int n1 = 0;
    for (int i = 0; i < n; i++) {
        if (is_lms(t, sa[i])) {
            sa[n1++] = sa[i];
        }
    }

    int prev = sa[0];
    names[prev] = 0;
    int cur_name = 0;
    for (int i = 1; i < n1; i++) {
        int cur = sa[i];
        if (!lms_equal(s, t, n, prev, cur)) {
            cur_name++;
        }
        names[cur] = cur_name;
        prev = cur;
    }

    int *s1 = (int *)malloc((size_t)n1 * sizeof(int));
    int *lms_pos = (int *)malloc((size_t)n1 * sizeof(int));
    int *sa1 = (int *)malloc((size_t)n1 * sizeof(int));
    if (!s1 || !lms_pos || !sa1) {
        free(s1);
        free(lms_pos);
        free(sa1);
        free(t);
        free(cnt);
        free(bkt);
        free(names);
        return -1;
    }

    int k1 = 0;
    for (int i = 0; i < n; i++) {
        if (names[i] >= 0) {
            s1[k1] = names[i];
            lms_pos[k1] = i;
            k1++;
        }
    }

    int rec_calls = 0;
    if (cur_name + 1 < n1) {
        int sub = sais_rec(s1, n1, cur_name + 1, sa1);
        if (sub < 0) rec_calls = -1;
        else rec_calls = 1 + sub;
    } else {
        for (int i = 0; i < n1; i++) {
            sa1[s1[i]] = i;
        }
    }

    if (rec_calls >= 0) {
        for (int i = 0; i < n; i++) sa[i] = -1;
        bucket_tails(cnt, alpha, bkt);
        for (int i = n1 - 1; i >= 0; i--) {
            int p = lms_pos[sa1[i]];
            int c = s[p];
            sa[bkt[c]--] = p;
        }
        induce_sort(s, t, cnt, n, alpha, sa, bkt);
    }

    free(s1);
    free(lms_pos);
    free(sa1);
    free(t);
    free(cnt);
    free(bkt);
    free(names);
    return rec_calls;
}

static int bwt_forward(const int *raw, int n, int *bwt_out, int *primary_idx_out) {
    int n_ext = n + 1;
    int *text = (int *)malloc((size_t)n_ext * sizeof(int));
    int *sa = (int *)malloc((size_t)n_ext * sizeof(int));
    if (!text || !sa) {
        free(text);
        free(sa);
        return -1;
    }
    for (int i = 0; i < n; i++) text[i] = raw[i] + 1;
    text[n] = 0;

    int rec_calls = sais_rec(text, n_ext, 257, sa);
    int pidx = 0;
    int out_i = 0;
    for (int i = 0; i < n_ext; i++) {
        if (sa[i] == 0) {
            pidx = i;
        } else {
            bwt_out[out_i++] = text[sa[i] - 1] - 1;
        }
    }
    *primary_idx_out = pidx;
    free(text);
    free(sa);
    return rec_calls;
}

static void bwt_inverse(const int *bwt, int n, int primary_idx, int *dec_out) {
    int n_ext = n + 1;
    int *l_full = (int *)malloc((size_t)n_ext * sizeof(int));
    int *lf = (int *)malloc((size_t)n_ext * sizeof(int));
    int cnt[257];
    int csum[257];
    memset(cnt, 0, sizeof(cnt));

    int bi = 0;
    for (int i = 0; i < n_ext; i++) {
        if (i == primary_idx) {
            l_full[i] = 0;
        } else {
            l_full[i] = bwt[bi++] + 1;
        }
        cnt[l_full[i]]++;
    }

    int sum = 0;
    for (int c = 0; c < 257; c++) {
        csum[c] = sum;
        sum += cnt[c];
    }

    for (int i = 0; i < n_ext; i++) {
        int sym = l_full[i];
        lf[i] = csum[sym]++;
    }

    int idx = 0;
    for (int k = n - 1; k >= 0; k--) {
        dec_out[k] = l_full[idx] - 1;
        idx = lf[idx];
    }

    free(l_full);
    free(lf);
}

static int mtf_encode(const int *bwt, int n, int *mtf_out) {
    int tab[256];
    for (int i = 0; i < 256; i++) tab[i] = i;
    int zeros = 0;
    for (int i = 0; i < n; i++) {
        int b = bwt[i];
        int pos = 0;
        while (pos < 256 && tab[pos] != b) pos++;
        mtf_out[i] = pos;
        if (pos == 0) {
            zeros++;
        } else {
            for (int j = pos; j > 0; j--) tab[j] = tab[j - 1];
            tab[0] = b;
        }
    }
    return zeros;
}

static void mtf_decode(const int *mtf, int n, int *bwt_out) {
    int tab[256];
    for (int i = 0; i < 256; i++) tab[i] = i;
    for (int i = 0; i < n; i++) {
        int pos = mtf[i];
        int b = tab[pos];
        bwt_out[i] = b;
        if (pos > 0) {
            for (int j = pos; j > 0; j--) tab[j] = tab[j - 1];
            tab[0] = b;
        }
    }
}

typedef struct {
    int len;
    int zero_runs;
    int max_zero_run;
} RleStats;

static RleStats rle_zero_encode(const int *mtf, int n, int *rle_out) {
    int out_len = 0;
    int zero_runs = 0;
    int max_zero_run = 0;
    int zrun = 0;

    for (int i = 0; i < n; i++) {
        int v = mtf[i];
        if (v == 0) {
            zrun++;
        } else {
            if (zrun > 0) {
                zero_runs++;
                if (zrun > max_zero_run) max_zero_run = zrun;
                int r = zrun;
                while (r > 0) {
                    if ((r & 1) == 1) {
                        rle_out[out_len++] = 0;
                    } else {
                        rle_out[out_len++] = 1;
                    }
                    r = (r - 1) >> 1;
                }
                zrun = 0;
            }
            if (v <= 253) {
                rle_out[out_len++] = v + 1;
            } else {
                rle_out[out_len++] = 255;
                rle_out[out_len++] = v - 254;
            }
        }
    }
    if (zrun > 0) {
        zero_runs++;
        if (zrun > max_zero_run) max_zero_run = zrun;
        int r = zrun;
        while (r > 0) {
            if ((r & 1) == 1) {
                rle_out[out_len++] = 0;
            } else {
                rle_out[out_len++] = 1;
            }
            r = (r - 1) >> 1;
        }
    }
    RleStats st = {out_len, zero_runs, max_zero_run};
    return st;
}

static int rle_zero_decode(const int *rle, int rle_len, int *mtf_out) {
    int out_len = 0;
    int i = 0;
    while (i < rle_len) {
        int b = rle[i];
        if (b == 0 || b == 1) {
            int zeros = 0;
            int place = 1;
            while (i < rle_len && (rle[i] == 0 || rle[i] == 1)) {
                zeros += (rle[i] + 1) * place;
                place <<= 1;
                i++;
            }
            for (int k = 0; k < zeros; k++) {
                mtf_out[out_len++] = 0;
            }
        } else if (b == 255) {
            int ex = (i + 1 < rle_len) ? rle[i + 1] : 0;
            mtf_out[out_len++] = 254 + ex;
            i += 2;
        } else {
            mtf_out[out_len++] = b - 1;
            i++;
        }
    }
    return out_len;
}

static int parse_pos_int(const char *s, int def) {
    if (!s || s[0] == '\0') return def;
    long long acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return def;
        acc = acc * 10 + d;
    }
    return acc > 0 ? (int)acc : def;
}

static int parse_cli_scale(int argc, char **argv) {
    int sc = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            sc = parse_pos_int(argv[i + 1], sc);
        } else if (i == 1 && strcmp(argv[i], "--scale") != 0) {
            sc = parse_pos_int(argv[i], sc);
        }
    }
    return sc;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int num_blocks = BASE_BLOCKS * scale;

    int *raw = (int *)malloc((size_t)BLOCK_SIZE * sizeof(int));
    int *bwt = (int *)malloc((size_t)BLOCK_SIZE * sizeof(int));
    int *mtf = (int *)malloc((size_t)BLOCK_SIZE * sizeof(int));
    int *rle = (int *)malloc((size_t)(BLOCK_SIZE * 2) * sizeof(int));
    int *mtf_dec = (int *)malloc((size_t)(BLOCK_SIZE * 2) * sizeof(int));
    int *bwt_dec = (int *)malloc((size_t)BLOCK_SIZE * sizeof(int));
    int *dec = (int *)malloc((size_t)BLOCK_SIZE * sizeof(int));
    if (!raw || !bwt || !mtf || !rle || !mtf_dec || !bwt_dec || !dec) {
        return 1;
    }

    Fnv64 raw_fnv = fnv_init();
    Fnv64 bwt_fnv = fnv_init();
    Fnv64 rle_fnv = fnv_init();
    Fnv64 dec_fnv = fnv_init();
    long long rle_bytes = 0;
    long long mtf_zeros = 0;
    long long zero_runs = 0;
    int max_zero_run = 0;
    long long sais_recs = 0;
    int blocks_ok = 0;
    long long mismatches = 0;

    for (int blk = 0; blk < num_blocks; blk++) {
        gen_block(blk, raw);
        for (int i = 0; i < BLOCK_SIZE; i++) raw_fnv = fnv_byte(raw_fnv, raw[i]);

        int pidx = 0;
        int recs = bwt_forward(raw, BLOCK_SIZE, bwt, &pidx);
        sais_recs += recs;
        for (int i = 0; i < BLOCK_SIZE; i++) bwt_fnv = fnv_byte(bwt_fnv, bwt[i]);
        bwt_fnv = fnv_byte(bwt_fnv, pidx & 255);
        bwt_fnv = fnv_byte(bwt_fnv, (pidx >> 8) & 255);

        int zc = mtf_encode(bwt, BLOCK_SIZE, mtf);
        mtf_zeros += zc;

        RleStats rs = rle_zero_encode(mtf, BLOCK_SIZE, rle);
        rle_bytes += rs.len;
        zero_runs += rs.zero_runs;
        if (rs.max_zero_run > max_zero_run) max_zero_run = rs.max_zero_run;
        for (int i = 0; i < rs.len; i++) rle_fnv = fnv_byte(rle_fnv, rle[i]);

        int dec_mtf_len = rle_zero_decode(rle, rs.len, mtf_dec);
        int ok = (dec_mtf_len == BLOCK_SIZE);
        if (ok) {
            mtf_decode(mtf_dec, BLOCK_SIZE, bwt_dec);
            bwt_inverse(bwt_dec, BLOCK_SIZE, pidx, dec);
        }
        for (int i = 0; i < BLOCK_SIZE; i++) {
            int b = ok ? dec[i] : 0;
            dec_fnv = fnv_byte(dec_fnv, b);
            if (!ok || b != raw[i]) {
                mismatches++;
                ok = 0;
            }
        }
        if (ok) blocks_ok++;
    }

    int rt_ok = (blocks_ok == num_blocks && mismatches == 0 &&
                 raw_fnv.hi == dec_fnv.hi && raw_fnv.lo == dec_fnv.lo) ? 1 : 0;

    printf(
        "comp_bwt_mtf_rle_sais scale=%d blocks=%d raw_bytes=%lld rle_bytes=%lld "
        "mtf_zeros=%lld zero_runs=%lld max_zero_run=%d sais_recs=%lld "
        "blocks_ok=%d roundtrip_ok=%d mismatches=%lld "
        "raw_fnv64=%08x%08x bwt_fnv64=%08x%08x rle_fnv64=%08x%08x dec_fnv64=%08x%08x\n",
        scale, num_blocks, (long long)num_blocks * (long long)BLOCK_SIZE, rle_bytes,
        mtf_zeros, zero_runs, max_zero_run, sais_recs,
        blocks_ok, rt_ok, mismatches,
        raw_fnv.hi, raw_fnv.lo, bwt_fnv.hi, bwt_fnv.lo,
        rle_fnv.hi, rle_fnv.lo, dec_fnv.hi, dec_fnv.lo
    );

    free(raw);
    free(bwt);
    free(mtf);
    free(rle);
    free(mtf_dec);
    free(bwt_dec);
    free(dec);
    return rt_ok == 1 ? 0 : 1;
}
