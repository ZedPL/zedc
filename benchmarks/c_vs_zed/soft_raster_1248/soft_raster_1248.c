#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static double fmin3(double a, double b, double c) {
    double m = (a < b) ? a : b;
    return (m < c) ? m : c;
}

static double fmax3(double a, double b, double c) {
    double m = (a > b) ? a : b;
    return (m > c) ? m : c;
}

static double edge_fn(double ax, double ay, double bx, double by, double px, double py) {
    return (bx - ax) * (py - ay) - (by - ay) * (px - ax);
}

static int64_t f64_quant(double v) {
    double sc = v * 1000000.0;
    if (sc < -1.0e12) sc = -1.0e12;
    if (sc > 1.0e12) sc = 1.0e12;
    return (int64_t)sc;
}

static void *rast_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 1000000LL;
    int64_t height = v % 1000000LL;
    int64_t width = 256;
    int64_t rows_per_shard = height / 8;
    int64_t y0 = sid * rows_per_shard;
    int64_t y1 = y0 + rows_per_shard;
    int64_t ntris = 48;

    int64_t hash = 0;
    int64_t covered = 0;

    for (int64_t y = y0; y < y1; y++) {
        double py = (double)y + 0.5;
        for (int64_t x = 0; x < width; x++) {
            double px = (double)x + 0.5;
            double best_z = 1.0e30;
            double best_rgb = 0.0;
            int64_t best_tri = -1;

            for (int64_t t = 0; t < ntris; t++) {
                double cx = 24.0 + (double)((t * 53 + 17) % 208);
                double cy = 24.0 + (double)((t * 71 + 31) % 208);
                double rad = 18.0 + (double)(t % 5) * 6.0;
                double x0 = cx - rad;
                double y0v = cy - rad * 0.6;
                double x1 = cx + rad * 0.9;
                double y1v = cy - rad * 0.4;
                double x2 = cx + 0.15 * rad * (double)((t % 3) - 1);
                double y2v = cy + rad;

                /* Per-triangle AABB early reject */
                if (px < fmin3(x0, x1, x2) || px > fmax3(x0, x1, x2) ||
                    py < fmin3(y0v, y1v, y2v) || py > fmax3(y0v, y1v, y2v)) {
                    continue;
                }

                double area = edge_fn(x0, y0v, x1, y1v, x2, y2v);
                if (area <= 1.0e-9) {
                    continue;
                }
                double w0 = edge_fn(x1, y1v, x2, y2v, px, py);
                double w1 = edge_fn(x2, y2v, x0, y0v, px, py);
                double w2 = edge_fn(x0, y0v, x1, y1v, px, py);
                if (w0 >= 0.0 && w1 >= 0.0 && w2 >= 0.0) {
                    double inv_a = 1.0 / area;
                    double l0 = w0 * inv_a;
                    double l1 = w1 * inv_a;
                    double l2 = w2 * inv_a;
                    double z0 = 1.5 + 0.12 * (double)(t % 11);
                    double z1 = z0 + 0.25;
                    double z2 = z0 + 0.10;
                    double z = l0 * z0 + l1 * z1 + l2 * z2;
                    if (z < best_z) {
                        best_z = z;
                        best_tri = t;
                        double r = 0.25 + 0.70 * l0;
                        double g = 0.20 + 0.75 * l1;
                        double b = 0.30 + 0.65 * l2;
                        best_rgb = r * 0.299 + g * 0.587 + b * 0.114;
                    }
                }
            }

            if (best_tri >= 0) {
                covered += 1;
                int64_t q = f64_quant(best_rgb) + f64_quant(best_z) * 3LL + best_tri * 19LL;
                hash = (hash * 31LL + (q % 1000000007LL) + 1000000007LL) % 1000000007LL;
            } else {
                hash = (hash * 31LL + 7LL) % 1000000007LL;
            }
        }
    }

    int64_t packed = (hash << 30) | (covered & 1073741823LL);
    return (void *)(intptr_t)packed;
}

static int get_threads(void) {
    const char *e = getenv("ZED_THREADS");
    if (!e || !*e) e = getenv("OMP_NUM_THREADS");
    if (!e || !*e) e = getenv("C_THREADS");
    int nt = (e && *e) ? atoi(e) : 1;
    if (nt < 1) nt = 1;
    if (nt > 16) nt = 16;
    return nt;
}

int main(void) {
    int nt = get_threads();
    const int shards = 8;
    const int64_t height = 256;
    int64_t hashes[8];
    int64_t covs[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)rast_worker(
                (void *)(intptr_t)(sid * 1000000LL + height));
            hashes[sid] = (rv >> 30) & 1073741823LL;
            covs[sid] = rv & 1073741823LL;
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(
                        &tids[j], NULL, rast_worker,
                        (void *)(intptr_t)(sid * 1000000LL + height)) != 0) {
                    return 91;
                }
            }
            for (int j = 0; j < batch; j++) {
                void *ret = NULL;
                if (pthread_join(tids[j], &ret) != 0) {
                    return 92;
                }
                int64_t rv = (int64_t)(intptr_t)ret;
                hashes[base + j] = (rv >> 30) & 1073741823LL;
                covs[base + j] = rv & 1073741823LL;
            }
        }
    }
    int64_t total_hash = 0;
    int64_t total_cov = 0;
    for (int i = 0; i < shards; i++) {
        total_hash = (total_hash * 131LL + hashes[i]) % 1000000007LL;
        total_cov += covs[i];
    }
    printf("SOFT_RASTER_1248 SHARDS=8 COVERED=%lld HASH=%lld\n",
           (long long)total_cov, (long long)total_hash);
    return 0;
}
