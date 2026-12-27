#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t f64_quant(double v) {
    double scaled = v * 1000000.0;
    if (scaled < -1.0e12) scaled = -1.0e12;
    if (scaled > 1.0e12) scaled = 1.0e12;
    return (int64_t)scaled;
}

static void *rt_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 1000000LL;
    int64_t height = v % 1000000LL;
    int64_t width = 256;
    int64_t rows_per_shard = height / 8;
    int64_t y0 = sid * rows_per_shard;
    int64_t y1 = y0 + rows_per_shard;
    int64_t nspheres = 16;

    int64_t sum_rgb = 0;
    int64_t hits = 0;
    double inv_w = 1.0 / (double)width;
    double inv_h = 1.0 / (double)height;

    /* Normalized directional light: (0.48, 0.80, -0.36) / sqrt(0.48^2+0.80^2+0.36^2) */
    double lx = 0.48;
    double ly = 0.80;
    double lz = -0.36;
    double linv = 1.0 / sqrt(lx * lx + ly * ly + lz * lz);
    lx = lx * linv;
    ly = ly * linv;
    lz = lz * linv;

    for (int64_t y = y0; y < y1; y++) {
        double py = 1.0 - 2.0 * (((double)y + 0.5) * inv_h);
        for (int64_t x = 0; x < width; x++) {
            double px = 2.0 * (((double)x + 0.5) * inv_w) - 1.0;
            double dz = 1.5;
            double dinv = 1.0 / sqrt(px * px + py * py + dz * dz);
            double dx = px * dinv;
            double dy = py * dinv;
            double dzn = dz * dinv;

            double best_t = 1.0e30;
            int64_t best_id = -1;
            double best_cx = 0.0;
            double best_cy = 0.0;
            double best_cz = 0.0;

            for (int64_t s = 0; s < nspheres; s++) {
                double sx = -1.75 + 0.5 * (double)(s % 8);
                double sy = -0.6 + 1.2 * (double)(s / 8);
                double sz = 3.2 + 0.45 * (double)((s * 3 + 1) % 7);
                double sr = 0.28 + 0.02 * (double)(s % 4);
                /* Camera at (0, 0, 0): oc = -center */
                double ocx = 0.0 - sx;
                double ocy = 0.0 - sy;
                double ocz = 0.0 - sz;
                double b = ocx * dx + ocy * dy + ocz * dzn;
                double c = ocx * ocx + ocy * ocy + ocz * ocz - sr * sr;
                double disc = b * b - c;
                if (disc > 0.0) {
                    double t = (0.0 - b) - sqrt(disc);
                    if (t > 1.0e-4 && t < best_t) {
                        best_t = t;
                        best_id = s;
                        best_cx = sx;
                        best_cy = sy;
                        best_cz = sz;
                    }
                }
            }

            if (best_id >= 0) {
                hits += 1;
                double hx = dx * best_t;
                double hy = dy * best_t;
                double hz = dzn * best_t;
                double nx = hx - best_cx;
                double ny = hy - best_cy;
                double nz = hz - best_cz;
                double ninv = 1.0 / sqrt(nx * nx + ny * ny + nz * nz);
                nx = nx * ninv;
                ny = ny * ninv;
                nz = nz * ninv;
                double ndl = nx * lx + ny * ly + nz * lz;
                double diff = (ndl > 0.0) ? ndl : 0.0;
                /* Half-vector specular (Blinn-Phong) */
                double hxv = lx - dx;
                double hyv = ly - dy;
                double hzv = lz - dzn;
                double hinv = 1.0 / sqrt(hxv * hxv + hyv * hyv + hzv * hzv);
                double ndh = nx * (hxv * hinv) + ny * (hyv * hinv) + nz * (hzv * hinv);
                double sp = (ndh > 0.0) ? ndh : 0.0;
                double sp2 = sp * sp;
                double sp4 = sp2 * sp2;
                double sp8 = sp4 * sp4;
                double rad = 0.12 + 0.78 * diff + 0.35 * sp8;
                int64_t q = f64_quant(rad) + best_id * 131LL;
                sum_rgb = (sum_rgb * 31LL + (q % 1000000007LL) + 1000000007LL) % 1000000007LL;
            } else {
                int64_t sky = f64_quant(0.5 * (dy + 1.0));
                sum_rgb = (sum_rgb * 31LL + (sky % 1000000007LL) + 1000000007LL) % 1000000007LL;
            }
        }
    }

    int64_t packed = (sum_rgb << 30) | (hits & 1073741823LL);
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
    const int64_t height = 512;
    int64_t sums[8];
    int64_t hits[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)rt_worker(
                (void *)(intptr_t)(sid * 1000000LL + height));
            sums[sid] = (rv >> 30) & 1073741823LL;
            hits[sid] = rv & 1073741823LL;
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(
                        &tids[j], NULL, rt_worker,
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
                sums[base + j] = (rv >> 30) & 1073741823LL;
                hits[base + j] = rv & 1073741823LL;
            }
        }
    }
    int64_t total_hash = 0;
    int64_t total_hits = 0;
    for (int i = 0; i < shards; i++) {
        total_hash = (total_hash * 131LL + sums[i]) % 1000000007LL;
        total_hits += hits[i];
    }
    printf("RAYTRACE_1248 SHARDS=8 HITS=%lld HASH=%lld\n",
           (long long)total_hits, (long long)total_hash);
    return 0;
}
