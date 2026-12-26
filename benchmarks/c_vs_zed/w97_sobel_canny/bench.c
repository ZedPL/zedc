#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    IMG_W = 512,
    IMG_H = 512,
    IMG_N = IMG_W * IMG_H,
    HALF_W = 256,
    HALF_H = 256,
    LOW_THRESH_SQ = 3600,
    HIGH_THRESH_SQ = 14400,
    TAN22_NUM = 424,
    TAN67_NUM = 2472,
    TAN_SHIFT = 10
};

static inline int clamp_i(int v, int lo, int hi) {
    if (v < lo) {
        return lo;
    }
    if (v > hi) {
        return hi;
    }
    return v;
}

static inline int abs_i(int v) {
    return v < 0 ? -v : v;
}

static void generate_image(int *img) {
    for (int y = 0; y < IMG_H; ++y) {
        int dy = y - HALF_H;
        int dy2 = dy * dy;
        int row = y * IMG_W;
        for (int x = 0; x < IMG_W; ++x) {
            int dx = x - HALF_W;
            int r2 = dx * dx + dy2;
            int ring = ((r2 >> 9) & 1) ? 180 : 40;
            int box1 = (x >= 64 && x < 192 && y >= 64 && y < 192) ? 90 : 0;
            int box2 = (x >= 320 && x < 448 && y >= 288 && y < 416) ? -70 : 0;
            int diag = ((x + y) >> 3) & 31;
            int tex = ((x * 73 + y * 137 + ((x ^ y) * 31)) & 31);
            int val = clamp_i(ring + box1 + box2 + diag + tex - 24, 0, 255);
            img[row + x] = val;
        }
    }
}

static void gaussian_blur_h(const int *src, int *dst) {
    for (int y = 0; y < IMG_H; ++y) {
        int row = y * IMG_W;
        for (int x = 0; x < IMG_W; ++x) {
            int x0 = clamp_i(x - 2, 0, IMG_W - 1);
            int x1 = clamp_i(x - 1, 0, IMG_W - 1);
            int x2 = x;
            int x3 = clamp_i(x + 1, 0, IMG_W - 1);
            int x4 = clamp_i(x + 2, 0, IMG_W - 1);
            int acc = src[row + x0]
                + 4 * src[row + x1]
                + 6 * src[row + x2]
                + 4 * src[row + x3]
                + src[row + x4]
                + 8;
            dst[row + x] = acc >> 4;
        }
    }
}

static void gaussian_blur_v(const int *src, int *dst) {
    for (int y = 0; y < IMG_H; ++y) {
        int y0 = clamp_i(y - 2, 0, IMG_H - 1) * IMG_W;
        int y1 = clamp_i(y - 1, 0, IMG_H - 1) * IMG_W;
        int y2 = y * IMG_W;
        int y3 = clamp_i(y + 1, 0, IMG_H - 1) * IMG_W;
        int y4 = clamp_i(y + 2, 0, IMG_H - 1) * IMG_W;
        for (int x = 0; x < IMG_W; ++x) {
            int acc = src[y0 + x]
                + 4 * src[y1 + x]
                + 6 * src[y2 + x]
                + 4 * src[y3 + x]
                + src[y4 + x]
                + 8;
            dst[y2 + x] = acc >> 4;
        }
    }
}

static void sobel_gradients(const int *blur, int *mag2, int *dir) {
    for (int i = 0; i < IMG_N; ++i) {
        mag2[i] = 0;
        dir[i] = 0;
    }
    for (int y = 1; y < IMG_H - 1; ++y) {
        int r_prev = (y - 1) * IMG_W;
        int r_curr = y * IMG_W;
        int r_next = (y + 1) * IMG_W;
        for (int x = 1; x < IMG_W - 1; ++x) {
            int tl = blur[r_prev + x - 1];
            int tc = blur[r_prev + x];
            int tr = blur[r_prev + x + 1];
            int ml = blur[r_curr + x - 1];
            int mr = blur[r_curr + x + 1];
            int bl = blur[r_next + x - 1];
            int bc = blur[r_next + x];
            int br = blur[r_next + x + 1];

            int gx = (tr + 2 * mr + br) - (tl + 2 * ml + bl);
            int gy = (bl + 2 * bc + br) - (tl + 2 * tc + tr);
            mag2[r_curr + x] = gx * gx + gy * gy;

            int ax = abs_i(gx);
            int ay = abs_i(gy);
            int ay_s = ay << TAN_SHIFT;
            int qdir;
            if (ay_s <= ax * TAN22_NUM) {
                qdir = 0;
            } else if (ay_s >= ax * TAN67_NUM) {
                qdir = 2;
            } else if ((gx >= 0 && gy >= 0) || (gx < 0 && gy < 0)) {
                qdir = 1;
            } else {
                qdir = 3;
            }
            dir[r_curr + x] = qdir;
        }
    }
}

static void nms_and_threshold(const int *mag2, const int *dir, int *edges) {
    for (int i = 0; i < IMG_N; ++i) {
        edges[i] = 0;
    }
    for (int y = 1; y < IMG_H - 1; ++y) {
        int row = y * IMG_W;
        for (int x = 1; x < IMG_W - 1; ++x) {
            int idx = row + x;
            int m = mag2[idx];
            if (m < LOW_THRESH_SQ) {
                continue;
            }
            int d = dir[idx];
            int n1;
            int n2;
            if (d == 0) {
                n1 = mag2[idx - 1];
                n2 = mag2[idx + 1];
            } else if (d == 1) {
                n1 = mag2[idx - IMG_W - 1];
                n2 = mag2[idx + IMG_W + 1];
            } else if (d == 2) {
                n1 = mag2[idx - IMG_W];
                n2 = mag2[idx + IMG_W];
            } else {
                n1 = mag2[idx - IMG_W + 1];
                n2 = mag2[idx + IMG_W - 1];
            }
            if (m >= n1 && m >= n2) {
                edges[idx] = (m >= HIGH_THRESH_SQ) ? 2 : 1;
            }
        }
    }
}

static void hysteresis_pass(const int *src, int *dst) {
    for (int i = 0; i < IMG_N; ++i) {
        dst[i] = 0;
    }
    for (int y = 1; y < IMG_H - 1; ++y) {
        int r_prev = (y - 1) * IMG_W;
        int r_curr = y * IMG_W;
        int r_next = (y + 1) * IMG_W;
        for (int x = 1; x < IMG_W - 1; ++x) {
            int v = src[r_curr + x];
            if (v == 2) {
                dst[r_curr + x] = 2;
            } else if (v == 1) {
                int has_strong = (src[r_prev + x - 1] == 2)
                    || (src[r_prev + x] == 2)
                    || (src[r_prev + x + 1] == 2)
                    || (src[r_curr + x - 1] == 2)
                    || (src[r_curr + x + 1] == 2)
                    || (src[r_next + x - 1] == 2)
                    || (src[r_next + x] == 2)
                    || (src[r_next + x + 1] == 2);
                dst[r_curr + x] = has_strong ? 2 : 0;
            }
        }
    }
}

static uint64_t fnv1a_update(uint64_t h, uint32_t v) {
    h ^= (uint64_t)v;
    h *= 0x00000100000001B3ULL;
    return h;
}

int main(void) {
    int *img = (int *)malloc((size_t)IMG_N * sizeof(int));
    int *tmp = (int *)malloc((size_t)IMG_N * sizeof(int));
    int *blur = (int *)malloc((size_t)IMG_N * sizeof(int));
    int *mag2 = (int *)malloc((size_t)IMG_N * sizeof(int));
    int *dir = (int *)malloc((size_t)IMG_N * sizeof(int));
    int *edges = (int *)malloc((size_t)IMG_N * sizeof(int));
    int *final_edges = (int *)malloc((size_t)IMG_N * sizeof(int));
    if (!img || !tmp || !blur || !mag2 || !dir || !edges || !final_edges) {
        free(img);
        free(tmp);
        free(blur);
        free(mag2);
        free(dir);
        free(edges);
        free(final_edges);
        return 1;
    }

    generate_image(img);
    gaussian_blur_h(img, tmp);
    gaussian_blur_v(tmp, blur);
    sobel_gradients(blur, mag2, dir);
    nms_and_threshold(mag2, dir, edges);
    hysteresis_pass(edges, final_edges);

    int edge_count = 0;
    int strong_nms = 0;
    int weak_nms = 0;
    uint64_t fnv = 0xCBF29CE484222325ULL;
    for (int i = 0; i < IMG_N; ++i) {
        if (edges[i] == 2) {
            ++strong_nms;
        } else if (edges[i] == 1) {
            ++weak_nms;
        }
        int e = final_edges[i];
        if (e == 2) {
            ++edge_count;
            fnv = fnv1a_update(fnv, (uint32_t)i);
            fnv = fnv1a_update(fnv, (uint32_t)mag2[i]);
        }
    }

    printf(
        "w97_sobel_canny w=%d h=%d edges=%d strong=%d weak=%d fnv1a=%016llx\n",
        IMG_W,
        IMG_H,
        edge_count,
        strong_nms,
        weak_nms,
        (unsigned long long)fnv
    );

    free(img);
    free(tmp);
    free(blur);
    free(mag2);
    free(dir);
    free(edges);
    free(final_edges);
    return 0;
}
