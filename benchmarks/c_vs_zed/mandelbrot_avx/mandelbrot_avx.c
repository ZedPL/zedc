/*
 * Deterministic Deep-Zoom Mandelbrot Escape-Time Benchmark (C99 Reference).
 *
 * Renders a 2D deep-zoom Mandelbrot grid centered at (-0.743643887037151, 0.131825904205330)
 * with span 0.002 and max_iter=256 (1x: 256x256, 8x: 512x1024 — exact 8x pixel scaling).
 * Applies exact cardioid and period-2 bulb fast rejection, strict IEEE-754 arithmetic
 * (-ffp-contract=off), 4-wide unroll-friendly row evaluation, 16-bin escape histogram,
 * and 64-bit FNV-1a checksums over every pixel's escape iteration.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const double CENTER_X = -0.743643887037151;
static const double CENTER_Y = 0.131825904205330;
static const double SPAN = 0.002;
static const int MAX_ITER = 256;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u16(uint64_t h, int v) {
    uint32_t u = (uint32_t)v;
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    return h;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

static inline int escape_pixel(double cx, double cy, int max_iter) {
    double xm = cx - 0.25;
    double cy2 = cy * cy;
    double q = xm * xm + cy2;
    if (q * (q + xm) <= 0.25 * cy2) {
        return max_iter;
    }
    double xp1 = cx + 1.0;
    if (xp1 * xp1 + cy2 <= 0.0625) {
        return max_iter;
    }
    double zx = 0.0;
    double zy = 0.0;
    double zx2 = 0.0;
    double zy2 = 0.0;
    int it = 0;
    while (it < max_iter && (zx2 + zy2) <= 4.0) {
        double nzy = (zx + zx) * zy + cy;
        double nzx = (zx2 - zy2) + cx;
        zx = nzx;
        zy = nzy;
        zx2 = zx * zx;
        zy2 = zy * zy;
        it++;
    }
    return it;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

typedef struct {
    int64_t total_iters;
    int64_t boundary_pixels;
    int64_t interior_pixels;
    uint64_t hist_checksum;
    uint64_t pixel_fnv64;
} RenderStats;

static RenderStats render_grid(int width, int height, int max_iter) {
    double half_span = 0.5 * SPAN;
    double x_min = CENTER_X - half_span;
    double y_min = CENTER_Y - half_span;
    double dx = SPAN / (double)width;
    double dy = SPAN / (double)height;

    int *row_buf = (int *)malloc((size_t)width * sizeof(int));
    if (!row_buf) {
        RenderStats empty = {0, 0, 0, 0, 0};
        return empty;
    }

    int64_t total_iters = 0;
    int64_t boundary_pixels = 0;
    int64_t interior_pixels = 0;
    uint64_t pixel_hash = FNV64_OFFSET;
    uint32_t hist[16] = {0};

    for (int py = 0; py < height; py++) {
        double cy = y_min + ((double)py + 0.5) * dy;
        int px = 0;
        for (; px + 3 < width; px += 4) {
            double cx0 = x_min + ((double)px + 0.5) * dx;
            double cx1 = x_min + ((double)(px + 1) + 0.5) * dx;
            double cx2 = x_min + ((double)(px + 2) + 0.5) * dx;
            double cx3 = x_min + ((double)(px + 3) + 0.5) * dx;
            row_buf[px] = escape_pixel(cx0, cy, max_iter);
            row_buf[px + 1] = escape_pixel(cx1, cy, max_iter);
            row_buf[px + 2] = escape_pixel(cx2, cy, max_iter);
            row_buf[px + 3] = escape_pixel(cx3, cy, max_iter);
        }
        for (; px < width; px++) {
            double cx = x_min + ((double)px + 0.5) * dx;
            row_buf[px] = escape_pixel(cx, cy, max_iter);
        }
        for (int i = 0; i < width; i++) {
            int it = row_buf[i];
            total_iters += (int64_t)it;
            if (it == max_iter) {
                interior_pixels++;
            } else if (it >= 16) {
                boundary_pixels++;
            }
            int bin = (it >= max_iter) ? 15 : (it >> 4);
            hist[bin]++;
            pixel_hash = fnv64_u16(pixel_hash, it);
        }
    }

    free(row_buf);

    uint64_t hist_hash = FNV64_OFFSET;
    for (int b = 0; b < 16; b++) {
        hist_hash = fnv64_u32(hist_hash, hist[b]);
    }

    RenderStats stats;
    stats.total_iters = total_iters;
    stats.boundary_pixels = boundary_pixels;
    stats.interior_pixels = interior_pixels;
    stats.hist_checksum = hist_hash;
    stats.pixel_fnv64 = pixel_hash;
    return stats;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int width = (scale == 8) ? 512 : 256;
    int height = (scale == 8) ? 1024 : (256 * scale);

    RenderStats st = render_grid(width, height, MAX_ITER);
    printf("mandelbrot_avx scale=%d width=%d height=%d max_iter=%d\n",
           scale, width, height, MAX_ITER);
    printf("result total_iters=%lld boundary=%lld interior=%lld hist_fnv64=%016llx fnv64=%016llx\n",
           (long long)st.total_iters,
           (long long)st.boundary_pixels,
           (long long)st.interior_pixels,
           (unsigned long long)st.hist_checksum,
           (unsigned long long)st.pixel_fnv64);
    return 0;
}
