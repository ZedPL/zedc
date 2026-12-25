/*
 * Deterministic Vulkan Compute Workgroup Blelloch Exclusive Prefix Scan
 * and 8-Pass 4-Bit LSD Radix Sort over u32 Keys/Values (C99 Reference).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define WG_SIZE 256
#define NUM_WGS 256
#define N_ELEMS (WG_SIZE * NUM_WGS)
#define RADIX_BINS 16
#define HIST_LEN (RADIX_BINS * NUM_WGS)
#define HIST_WGS (HIST_LEN / WG_SIZE)
#define M32 4294967295ULL

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t total_elems;
    int64_t total_wgs;
    int64_t sort_ok;
    int64_t scan_ok;
    int64_t stable_ties;
    uint32_t xor_keys;
    uint32_t xor_vals;
    Hash64 sort_chk;
    Hash64 scan_chk;
} BenchStats;

static int parse_scale(const char *s) {
    if (!s || !*s) return 1;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return 1;
        acc = acc * 10 + (*p - '0');
        if (acc > 1000000) return 1;
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

static uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static Hash64 fnv64_u32(Hash64 h, uint32_t v) {
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    for (int k = 0; k < 4; k++) {
        uint32_t b = (v >> (k * 8)) & 255U;
        uint32_t x = lo ^ b;
        uint64_t p = (uint64_t)x * 435ULL;
        uint64_t nhi = (uint64_t)hi * 435ULL + (uint64_t)(x & 16777215U) * 256ULL + (p >> 32);
        hi = (uint32_t)(nhi & M32);
        lo = (uint32_t)(p & M32);
    }
    Hash64 out = {hi, lo};
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv64_u32(h, (uint32_t)(u & M32));
    return fnv64_u32(h, (uint32_t)((u >> 32) & M32));
}

/* Single-workgroup Blelloch exclusive prefix scan over a power-of-2 slice. */
static int64_t blelloch_wg_scan(int64_t *buf, int off, int len) {
    for (int stride = 1; stride < len; stride <<= 1) {
        int step = stride << 1;
        for (int i = 0; i < len; i += step) {
            buf[off + i + step - 1] += buf[off + i + stride - 1];
        }
    }
    int64_t total = buf[off + len - 1];
    buf[off + len - 1] = 0;
    for (int stride = len >> 1; stride >= 1; stride >>= 1) {
        int step = stride << 1;
        for (int i = 0; i < len; i += step) {
            int64_t left = buf[off + i + stride - 1];
            int64_t right = buf[off + i + step - 1];
            buf[off + i + stride - 1] = right;
            buf[off + i + step - 1] = left + right;
        }
    }
    return total;
}

/* Hierarchical multi-workgroup Vulkan compute Blelloch exclusive prefix scan. */
static int64_t vk_blelloch_scan(int64_t *buf, int num_wgs, int64_t *wg_sums) {
    for (int wg = 0; wg < num_wgs; wg++) {
        wg_sums[wg] = blelloch_wg_scan(buf, wg * WG_SIZE, WG_SIZE);
    }
    int64_t grand = blelloch_wg_scan(wg_sums, 0, num_wgs);
    for (int wg = 0; wg < num_wgs; wg++) {
        int64_t add = wg_sums[wg];
        if (add != 0) {
            int base = wg * WG_SIZE;
            for (int j = 0; j < WG_SIZE; j++) {
                buf[base + j] += add;
            }
        }
    }
    return grand;
}

/* Single 4-bit radix sort pass: histogram -> Blelloch scan -> stable scatter. */
static int64_t radix_pass(const uint32_t *keys_in, const uint32_t *vals_in, uint32_t *keys_out,
                          uint32_t *vals_out, int64_t *hist, int64_t *h_sums, int shift) {
    int64_t lbin[RADIX_BINS];
    for (int wg = 0; wg < NUM_WGS; wg++) {
        for (int d = 0; d < RADIX_BINS; d++) {
            lbin[d] = 0;
        }
        int base = wg * WG_SIZE;
        for (int j = 0; j < WG_SIZE; j++) {
            int d = (int)((keys_in[base + j] >> shift) & 15U);
            lbin[d] += 1;
        }
        for (int d = 0; d < RADIX_BINS; d++) {
            hist[d * NUM_WGS + wg] = lbin[d];
        }
    }

    int64_t total = vk_blelloch_scan(hist, HIST_WGS, h_sums);

    for (int wg = 0; wg < NUM_WGS; wg++) {
        for (int d = 0; d < RADIX_BINS; d++) {
            lbin[d] = hist[d * NUM_WGS + wg];
        }
        int base = wg * WG_SIZE;
        for (int j = 0; j < WG_SIZE; j++) {
            uint32_t k = keys_in[base + j];
            uint32_t v = vals_in[base + j];
            int d = (int)((k >> shift) & 15U);
            int dst = (int)lbin[d];
            lbin[d] = (int64_t)(dst + 1);
            keys_out[dst] = k;
            vals_out[dst] = v;
        }
    }
    return total;
}

static uint32_t fill_batch(uint32_t *keys, uint32_t *vals, uint32_t seed) {
    uint32_t s = seed;
    for (int i = 0; i < N_ELEMS; i++) {
        s = xorshift32(s);
        uint32_t s2 = xorshift32(s);
        uint32_t k = ((i & 3) == 0) ? (((s >> 20) << 16) | (s & 255U)) : s;
        uint32_t v = ((uint32_t)i & 65535U) | (((s2 ^ 42405U) & 65535U) << 16);
        keys[i] = k;
        vals[i] = v;
        s = s2;
    }
    return s;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int batches = 6 * scale;

    uint32_t *ka = (uint32_t *)malloc((size_t)N_ELEMS * sizeof(uint32_t));
    uint32_t *va = (uint32_t *)malloc((size_t)N_ELEMS * sizeof(uint32_t));
    uint32_t *kb = (uint32_t *)malloc((size_t)N_ELEMS * sizeof(uint32_t));
    uint32_t *vb = (uint32_t *)malloc((size_t)N_ELEMS * sizeof(uint32_t));
    int64_t *scan_buf = (int64_t *)malloc((size_t)N_ELEMS * sizeof(int64_t));
    int64_t *wg_sums = (int64_t *)malloc((size_t)NUM_WGS * sizeof(int64_t));
    int64_t *hist = (int64_t *)malloc((size_t)HIST_LEN * sizeof(int64_t));
    int64_t *h_sums = (int64_t *)malloc((size_t)HIST_WGS * sizeof(int64_t));
    if (!ka || !va || !kb || !vb || !scan_buf || !wg_sums || !hist || !h_sums) return 1;

    BenchStats st = {0, 0, 0, 0, 0, 0, 0, {3421674724U, 2216829733U}, {3421674724U, 2216829733U}};
    uint32_t seed = 2463534242U;

    for (int b = 0; b < batches; b++) {
        seed = fill_batch(ka, va, seed ^ (uint32_t)((b + 1) * 2654435761U));

        int64_t pass_sum = 0;
        for (int p = 0; p < 8; p++) {
            int shift = p * 4;
            if ((p & 1) == 0) {
                pass_sum += radix_pass(ka, va, kb, vb, hist, h_sums, shift);
            } else {
                pass_sum += radix_pass(kb, vb, ka, va, hist, h_sums, shift);
            }
            st.total_wgs += NUM_WGS * 2 + HIST_WGS * 2 + 1;
        }

        int ok_sort = (pass_sum == (int64_t)N_ELEMS * 8);
        int64_t ties = 0;
        for (int i = 0; i < N_ELEMS; i++) {
            scan_buf[i] = (int64_t)ka[i];
            if (i > 0) {
                if (ka[i - 1] > ka[i]) {
                    ok_sort = 0;
                } else if (ka[i - 1] == ka[i]) {
                    ties += 1;
                    if ((va[i - 1] & 65535U) >= (va[i] & 65535U)) {
                        ok_sort = 0;
                    }
                }
            }
        }

        int64_t grand = vk_blelloch_scan(scan_buf, NUM_WGS, wg_sums);
        st.total_wgs += NUM_WGS * 2 + 1;

        int ok_scan = (scan_buf[0] == 0);
        for (int i = 0; i < N_ELEMS - 1; i++) {
            if (scan_buf[i] + (int64_t)ka[i] != scan_buf[i + 1]) {
                ok_scan = 0;
            }
        }
        if (scan_buf[N_ELEMS - 1] + (int64_t)ka[N_ELEMS - 1] != grand) {
            ok_scan = 0;
        }

        uint32_t xk = st.xor_keys;
        uint32_t xv = st.xor_vals;
        Hash64 schk = st.sort_chk;
        Hash64 pchk = st.scan_chk;
        for (int i = 0; i < N_ELEMS; i++) {
            xk ^= ka[i];
            xv ^= va[i];
            if ((i & 15) == 0) {
                schk = fnv64_u32(fnv64_u32(schk, ka[i]), va[i]);
                pchk = fnv64_i64(pchk, scan_buf[i]);
            }
        }
        schk = fnv64_u32(fnv64_u32(schk, ka[N_ELEMS - 1]), va[N_ELEMS - 1]);
        pchk = fnv64_i64(pchk, grand);

        st.total_elems += N_ELEMS;
        st.sort_ok += ok_sort;
        st.scan_ok += ok_scan;
        st.stable_ties += ties;
        st.xor_keys = xk;
        st.xor_vals = xv;
        st.sort_chk = schk;
        st.scan_chk = pchk;
    }

    printf("vulkan_compute_prefix_scan_radix_sort scale=%d n=%d wg=%d batches=%d passes=8\n",
           scale, N_ELEMS, WG_SIZE, batches);
    printf("result total_elems=%lld total_wgs=%lld sort_ok=%lld scan_ok=%lld stable_ties=%lld"
           " xor_keys=%08x xor_vals=%08x sort_fnv64=%08x%08x scan_fnv64=%08x%08x\n",
           (long long)st.total_elems, (long long)st.total_wgs, (long long)st.sort_ok,
           (long long)st.scan_ok, (long long)st.stable_ties, st.xor_keys, st.xor_vals,
           st.sort_chk.hi, st.sort_chk.lo, st.scan_chk.hi, st.scan_chk.lo);

    free(ka);
    free(va);
    free(kb);
    free(vb);
    free(scan_buf);
    free(wg_sums);
    free(hist);
    free(h_sums);
    return 0;
}
