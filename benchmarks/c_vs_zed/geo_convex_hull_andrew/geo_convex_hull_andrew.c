/*
 * Andrew's Monotone-Chain 2D Convex Hull + Rotating-Calipers Diameter Benchmark (C99).
 *
 * Computes the strictly convex 2D hull, rotating-calipers maximum squared diameter,
 * sum of squared edge lengths (perimeter^2), and twice the signed polygon area (area*2)
 * over 65,536 deterministic integer points per round using 4-pass 10-bit LSD radix sort
 * on 40-bit packed (x << 20 | y) coordinates.
 *
 * Bit-exact parity with Pure-Zed (`geo_convex_hull_andrew.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_ROUNDS 6
#define N_PTS 65536
#define RADIX_BITS 10
#define RADIX_SIZE 1024
#define RADIX_MASK 1023
#define COORD_BITS 20
#define COORD_MASK 1048575LL
#define CENTER 524288LL
#define QUARTER 262144LL
#define DISK_R2 230400000000LL

#define M31 2147483647LL
#define M32 4294967295ULL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define SEED_BASE 314159265LL
#define SEED_STRIDE 1664525LL

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static inline U64 fnv_init(void) {
    U64 h = {3421674724U, 2216829733U};
    return h;
}

static inline U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t x = (uint64_t)h.lo ^ ((uv >> (k * 8)) & 255ULL);
        uint64_t xmul = x * 435ULL;
        uint64_t nh = ((uint64_t)h.hi * 435ULL + (xmul >> 32) + ((x & 16777215ULL) * 256ULL)) & M32;
        h.hi = (uint32_t)nh;
        h.lo = (uint32_t)(xmul & M32);
    }
    return h;
}

static inline int64_t lcg_next(int64_t s) {
    return ((s & M31) * LCG_MUL + LCG_INC) & M31;
}

static inline int64_t dist2_pts(int64_t a, int64_t b) {
    int64_t dx = (b >> COORD_BITS) - (a >> COORD_BITS);
    int64_t dy = (b & COORD_MASK) - (a & COORD_MASK);
    return dx * dx + dy * dy;
}

static void gen_points(int64_t round_idx, int64_t *pts) {
    int64_t rng = lcg_next((SEED_BASE + round_idx * SEED_STRIDE) & M31);
    for (int64_t i = 0; i < N_PTS; i++) {
        if ((i & 255) == 0 && i > 0) {
            pts[i] = pts[i - 1];
        } else {
            int64_t r1 = lcg_next(rng);
            int64_t r2 = lcg_next(r1);
            rng = r2;
            int64_t ax = (r1 >> 11) & COORD_MASK;
            int64_t ay = (r2 >> 11) & COORD_MASK;
            int64_t ux = ax - CENTER;
            int64_t uy = ay - CENTER;
            int64_t px = ax;
            int64_t py = ay;
            if (ux * ux + uy * uy > DISK_R2) {
                px = QUARTER + (ax >> 1);
                py = QUARTER + (ay >> 1);
            }
            pts[i] = (px << COORD_BITS) | py;
        }
    }
}

static void radix_pass(const int64_t *src, int64_t *dst, int64_t *cnt, int shift) {
    for (int i = 0; i < RADIX_SIZE; i++) {
        cnt[i] = 0;
    }
    for (int64_t i = 0; i < N_PTS; i++) {
        int64_t b = (src[i] >> shift) & RADIX_MASK;
        cnt[b]++;
    }
    int64_t sum = 0;
    for (int i = 0; i < RADIX_SIZE; i++) {
        int64_t c = cnt[i];
        cnt[i] = sum;
        sum += c;
    }
    for (int64_t i = 0; i < N_PTS; i++) {
        int64_t v = src[i];
        int64_t b = (v >> shift) & RADIX_MASK;
        int64_t pos = cnt[b];
        dst[pos] = v;
        cnt[b] = pos + 1;
    }
}

static void radix_sort_40(int64_t *pts, int64_t *tmp, int64_t *cnt) {
    radix_pass(pts, tmp, cnt, 0);
    radix_pass(tmp, pts, cnt, 10);
    radix_pass(pts, tmp, cnt, 20);
    radix_pass(tmp, pts, cnt, 30);
}

static int64_t dedup_sorted(int64_t *pts) {
    int64_t u = 1;
    for (int64_t i = 1; i < N_PTS; i++) {
        int64_t v = pts[i];
        if (v != pts[u - 1]) {
            pts[u] = v;
            u++;
        }
    }
    return u;
}

static int64_t build_convex_hull(const int64_t *pts, int64_t u, int64_t *hull) {
    int64_t k = 0;
    for (int64_t i = 0; i < u; i++) {
        int64_t p = pts[i];
        int64_t px = p >> COORD_BITS;
        int64_t py = p & COORD_MASK;
        while (k >= 2) {
            int64_t a = hull[k - 2];
            int64_t b = hull[k - 1];
            int64_t ax = a >> COORD_BITS;
            int64_t ay = a & COORD_MASK;
            int64_t bx = b >> COORD_BITS;
            int64_t by = b & COORD_MASK;
            if ((bx - ax) * (py - ay) - (by - ay) * (px - ax) <= 0) {
                k--;
            } else {
                break;
            }
        }
        hull[k++] = p;
    }
    int64_t t = k + 1;
    for (int64_t i = u - 2; i >= 0; i--) {
        int64_t p = pts[i];
        int64_t px = p >> COORD_BITS;
        int64_t py = p & COORD_MASK;
        while (k >= t) {
            int64_t a = hull[k - 2];
            int64_t b = hull[k - 1];
            int64_t ax = a >> COORD_BITS;
            int64_t ay = a & COORD_MASK;
            int64_t bx = b >> COORD_BITS;
            int64_t by = b & COORD_MASK;
            if ((bx - ax) * (py - ay) - (by - ay) * (px - ax) <= 0) {
                k--;
            } else {
                break;
            }
        }
        hull[k++] = p;
    }
    return (k > 1) ? (k - 1) : k;
}

static int64_t rotating_calipers_diam2(const int64_t *hull, int64_t h) {
    if (h < 2) {
        return 0;
    }
    if (h == 2) {
        return dist2_pts(hull[0], hull[1]);
    }
    int64_t diam2 = 0;
    int64_t j = 1;
    for (int64_t i = 0; i < h; i++) {
        int64_t ni = (i + 1 == h) ? 0 : (i + 1);
        int64_t pi = hull[i];
        int64_t pni = hull[ni];
        int64_t ex = (pni >> COORD_BITS) - (pi >> COORD_BITS);
        int64_t ey = (pni & COORD_MASK) - (pi & COORD_MASK);
        for (;;) {
            int64_t nj = (j + 1 == h) ? 0 : (j + 1);
            int64_t pj = hull[j];
            int64_t pnj = hull[nj];
            int64_t fx = (pnj >> COORD_BITS) - (pj >> COORD_BITS);
            int64_t fy = (pnj & COORD_MASK) - (pj & COORD_MASK);
            if (ex * fy - ey * fx > 0) {
                j = nj;
            } else {
                break;
            }
        }
        int64_t d1 = dist2_pts(pi, hull[j]);
        if (d1 > diam2) {
            diam2 = d1;
        }
        int64_t d2 = dist2_pts(pni, hull[j]);
        if (d2 > diam2) {
            diam2 = d2;
        }
    }
    return diam2;
}

static void hull_metrics(const int64_t *hull, int64_t h, int64_t *out_perim2, int64_t *out_area2) {
    int64_t perim2 = 0;
    int64_t area2 = 0;
    for (int64_t i = 0; i < h; i++) {
        int64_t ni = (i + 1 == h) ? 0 : (i + 1);
        int64_t a = hull[i];
        int64_t b = hull[ni];
        int64_t ax = a >> COORD_BITS;
        int64_t ay = a & COORD_MASK;
        int64_t bx = b >> COORD_BITS;
        int64_t by = b & COORD_MASK;
        int64_t dx = bx - ax;
        int64_t dy = by - ay;
        perim2 += dx * dx + dy * dy;
        area2 += ax * by - ay * bx;
    }
    *out_perim2 = perim2;
    *out_area2 = area2;
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc < 2) {
        return 1;
    }
    const char *s = argv[1];
    int64_t a = 0;
    int ok = (s[0] != '\0');
    for (int i = 0; s[i] != '\0' && ok; i++) {
        int d = (unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && a <= 1000000) {
            a = a * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_rounds = BASE_ROUNDS * scale;

    int64_t *pts = (int64_t *)malloc((size_t)N_PTS * sizeof(int64_t));
    int64_t *tmp = (int64_t *)malloc((size_t)N_PTS * sizeof(int64_t));
    int64_t *cnt = (int64_t *)malloc((size_t)RADIX_SIZE * sizeof(int64_t));
    int64_t *hull = (int64_t *)malloc((size_t)(N_PTS + 2) * sizeof(int64_t));
    if (!pts || !tmp || !cnt || !hull) {
        free(pts);
        free(tmp);
        free(cnt);
        free(hull);
        return 1;
    }

    int64_t r0_hull = 0;
    int64_t r0_diam2 = 0;
    int64_t r0_perim2 = 0;
    int64_t r0_area2 = 0;
    int64_t sum_hull = 0;
    int64_t sum_diam2 = 0;
    int64_t sum_perim2 = 0;
    int64_t sum_area2 = 0;
    U64 chk = fnv_init();

    for (int64_t r = 0; r < total_rounds; r++) {
        gen_points(r, pts);
        radix_sort_40(pts, tmp, cnt);
        int64_t u = dedup_sorted(pts);
        int64_t h = build_convex_hull(pts, u, hull);
        int64_t diam2 = rotating_calipers_diam2(hull, h);
        int64_t perim2 = 0;
        int64_t area2 = 0;
        hull_metrics(hull, h, &perim2, &area2);

        if (r == 0) {
            r0_hull = h;
            r0_diam2 = diam2;
            r0_perim2 = perim2;
            r0_area2 = area2;
        }
        sum_hull += h;
        sum_diam2 += diam2;
        sum_perim2 += perim2;
        sum_area2 += area2;

        chk = fnv_i64(chk, u);
        chk = fnv_i64(chk, h);
        chk = fnv_i64(chk, diam2);
        chk = fnv_i64(chk, perim2);
        chk = fnv_i64(chk, area2);
        for (int64_t i = 0; i < h; i++) {
            chk = fnv_i64(chk, hull[i]);
        }
    }

    printf(
        "geo_convex_hull_andrew scale=%lld rounds=%lld n=%d hull_count=%lld diam2=%lld perim2=%lld area2=%lld sum_hull=%lld sum_diam2=%lld sum_perim2=%lld sum_area2=%lld chk=%08x%08x\n",
        (long long)scale,
        (long long)total_rounds,
        N_PTS,
        (long long)r0_hull,
        (long long)r0_diam2,
        (long long)r0_perim2,
        (long long)r0_area2,
        (long long)sum_hull,
        (long long)sum_diam2,
        (long long)sum_perim2,
        (long long)sum_area2,
        chk.hi,
        chk.lo
    );

    free(pts);
    free(tmp);
    free(cnt);
    free(hull);
    return 0;
}
