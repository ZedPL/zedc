#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static double fmin2(double a, double b) { return (a < b) ? a : b; }
static double fmax2(double a, double b) { return (a > b) ? a : b; }

static int64_t f64_quant(double v) {
    double sc = v * 1000000.0;
    if (sc < -1.0e12) sc = -1.0e12;
    if (sc > 1.0e12) sc = 1.0e12;
    return (int64_t)sc;
}

/* Leaf i in 0..31 lies on a deterministic 4x4x2 grid in world space. */
static void leaf_bounds(int64_t leaf, double *mnx, double *mny, double *mnz,
                        double *mxx, double *mxy, double *mxz) {
    int64_t gx = leaf & 3LL;
    int64_t gy = (leaf >> 2) & 3LL;
    int64_t gz = (leaf >> 4) & 1LL;
    double cx = -1.5 + 1.0 * (double)gx;
    double cy = -1.5 + 1.0 * (double)gy;
    double cz = 3.5 + 1.2 * (double)gz;
    double r = 0.34 + 0.02 * (double)(leaf & 3LL);
    *mnx = cx - r;
    *mny = cy - r;
    *mnz = cz - r;
    *mxx = cx + r;
    *mxy = cy + r;
    *mxz = cz + r;
}

/* Node n in 1..63 encloses leaves [lo, hi] in 0..31. */
static void node_bounds(int64_t n, double *mnx, double *mny, double *mnz,
                        double *mxx, double *mxy, double *mxz) {
    int64_t lo = n;
    int64_t hi = n;
    while (lo < 32) {
        lo = lo * 2;
        hi = hi * 2 + 1;
    }
    lo -= 32;
    hi -= 32;
    double bx0 = 1.0e30, by0 = 1.0e30, bz0 = 1.0e30;
    double bx1 = -1.0e30, by1 = -1.0e30, bz1 = -1.0e30;
    for (int64_t lf = lo; lf <= hi; lf++) {
        double lx0, ly0, lz0, lx1, ly1, lz1;
        leaf_bounds(lf, &lx0, &ly0, &lz0, &lx1, &ly1, &lz1);
        bx0 = fmin2(bx0, lx0);
        by0 = fmin2(by0, ly0);
        bz0 = fmin2(bz0, lz0);
        bx1 = fmax2(bx1, lx1);
        by1 = fmax2(by1, ly1);
        bz1 = fmax2(bz1, lz1);
    }
    *mnx = bx0;
    *mny = by0;
    *mnz = bz0;
    *mxx = bx1;
    *mxy = by1;
    *mxz = bz1;
}

static int64_t next_node(int64_t n) {
    while ((n & 1LL) == 1LL) {
        n = n >> 1;
    }
    return (n == 0) ? 0 : (n + 1);
}

static void *bvh_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 1000000LL;
    int64_t rays = v % 1000000LL;
    int64_t state = ((sid + 1) * 104729LL + 98765LL) % 2147483647LL;
    int64_t hash = 0;
    int64_t hits = 0;

    for (int64_t r = 0; r < rays; r++) {
        state = (state * 1103515245LL + 12345LL) & 2147483647LL;
        double px = -1.8 + 3.6 * ((double)(state & 65535LL) / 65535.0);
        state = (state * 1103515245LL + 12345LL) & 2147483647LL;
        double py = -1.8 + 3.6 * ((double)(state & 65535LL) / 65535.0);
        double pz = 3.0;
        double dinv = 1.0 / sqrt(px * px + py * py + pz * pz);
        double dx = px * dinv;
        double dy = py * dinv;
        double dz = pz * dinv;
        double ix = (dx * dx < 1.0e-24) ? ((dx < 0.0) ? -1.0e12 : 1.0e12) : (1.0 / dx);
        double iy = (dy * dy < 1.0e-24) ? ((dy < 0.0) ? -1.0e12 : 1.0e12) : (1.0 / dy);
        double iz = (dz * dz < 1.0e-24) ? ((dz < 0.0) ? -1.0e12 : 1.0e12) : (1.0 / dz);

        double best_t = 1.0e30;
        int64_t best_leaf = -1;
        int64_t visited = 0;
        int64_t node = 1;
        while (node != 0) {
            visited += 1;
            double mnx, mny, mnz, mxx, mxy, mxz;
            node_bounds(node, &mnx, &mny, &mnz, &mxx, &mxy, &mxz);
            double tx0 = mnx * ix;
            double tx1 = mxx * ix;
            double tmin = fmin2(tx0, tx1);
            double tmax = fmax2(tx0, tx1);
            double ty0 = mny * iy;
            double ty1 = mxy * iy;
            tmin = fmax2(tmin, fmin2(ty0, ty1));
            tmax = fmin2(tmax, fmax2(ty0, ty1));
            double tz0 = mnz * iz;
            double tz1 = mxz * iz;
            tmin = fmax2(tmin, fmin2(tz0, tz1));
            tmax = fmin2(tmax, fmax2(tz0, tz1));

            if (tmax >= fmax2(1.0e-4, tmin) && tmin < best_t) {
                if (node >= 32) {
                    int64_t lf = node - 32;
                    int64_t gx = lf & 3LL;
                    int64_t gy = (lf >> 2) & 3LL;
                    int64_t gz = (lf >> 4) & 1LL;
                    double cx = -1.5 + 1.0 * (double)gx;
                    double cy = -1.5 + 1.0 * (double)gy;
                    double cz = 3.5 + 1.2 * (double)gz;
                    double sr = 0.34 + 0.02 * (double)(lf & 3LL);
                    double b = (0.0 - cx) * dx + (0.0 - cy) * dy + (0.0 - cz) * dz;
                    double c = cx * cx + cy * cy + cz * cz - sr * sr;
                    double disc = b * b - c;
                    if (disc > 0.0) {
                        double t = (0.0 - b) - sqrt(disc);
                        if (t > 1.0e-4 && t < best_t) {
                            best_t = t;
                            best_leaf = lf;
                        }
                    }
                    node = next_node(node);
                } else {
                    node = node * 2;
                }
            } else {
                node = next_node(node);
            }
        }
        if (best_leaf >= 0) {
            hits += 1;
            int64_t q = f64_quant(best_t) + best_leaf * 97LL + visited * 7LL;
            hash = (hash * 31LL + (q % 1000000007LL) + 1000000007LL) % 1000000007LL;
        } else {
            hash = (hash * 31LL + visited) % 1000000007LL;
        }
    }

    int64_t packed = (hash << 30) | (hits & 1073741823LL);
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
    const int64_t rays = 16000;
    int64_t hashes[8];
    int64_t hits[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)bvh_worker(
                (void *)(intptr_t)(sid * 1000000LL + rays));
            hashes[sid] = (rv >> 30) & 1073741823LL;
            hits[sid] = rv & 1073741823LL;
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(
                        &tids[j], NULL, bvh_worker,
                        (void *)(intptr_t)(sid * 1000000LL + rays)) != 0) {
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
                hits[base + j] = rv & 1073741823LL;
            }
        }
    }
    int64_t total_hash = 0;
    int64_t total_hits = 0;
    for (int i = 0; i < shards; i++) {
        total_hash = (total_hash * 131LL + hashes[i]) % 1000000007LL;
        total_hits += hits[i];
    }
    printf("BVH_1248 SHARDS=8 HITS=%lld HASH=%lld\n",
           (long long)total_hits, (long long)total_hash);
    return 0;
}
