#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t wrap_delta(int64_t d) {
    if (d > 4096LL) return d - 8192LL;
    if (d < -4096LL) return d + 8192LL;
    return d;
}

static int64_t wrap_pos(int64_t x) {
    if (x < 0LL) return x + 8192LL;
    if (x >= 8192LL) return x - 8192LL;
    return x;
}

static int64_t clamp_v(int64_t v) {
    if (v > 2048LL) return 2048LL;
    if (v < -2048LL) return -2048LL;
    return v;
}

static int64_t lj_fmag(int64_t dx, int64_t dy) {
    int64_t r2 = (dx * dx + dy * dy) >> 10;
    if (r2 < 768LL) r2 = 768LL;
    if (r2 > 16384LL) return 0LL;
    int64_t inv2 = 1048576LL / r2;
    int64_t inv4 = (inv2 * inv2) >> 10;
    int64_t inv6 = (inv4 * inv2) >> 10;
    int64_t inv12 = (inv6 * inv6) >> 10;
    int64_t fm = (((2LL * inv12 - inv6) * inv2 + 1073741824LL) >> 12) - 262144LL;
    if (fm > 4096LL) fm = 4096LL;
    if (fm < -4096LL) fm = -4096LL;
    return fm;
}

static void *md_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 100000000LL;
    int64_t steps = v % 100000000LL;
    int64_t x0 = 1500LL + sid * 137LL;
    int64_t y0 = 1500LL + sid * 89LL;
    int64_t vx0 = 120LL + sid * 17LL;
    int64_t vy0 = -90LL + sid * 13LL;
    int64_t x1 = 3100LL + sid * 73LL;
    int64_t y1 = 1900LL + sid * 101LL;
    int64_t vx1 = -110LL + sid * 11LL;
    int64_t vy1 = 140LL - sid * 19LL;
    int64_t x2 = 2300LL + sid * 59LL;
    int64_t y2 = 3400LL + sid * 67LL;
    int64_t vx2 = -10LL - sid * 28LL;
    int64_t vy2 = -50LL + sid * 6LL;
    int64_t ke_acc = 0;
    for (int64_t t = 0; t < steps; t++) {
        int64_t dx01 = wrap_delta(x0 - x1);
        int64_t dy01 = wrap_delta(y0 - y1);
        int64_t fm01 = lj_fmag(dx01, dy01);
        int64_t fx01 = ((fm01 * dx01 + 1073741824LL) >> 10) - 1048576LL;
        int64_t fy01 = ((fm01 * dy01 + 1073741824LL) >> 10) - 1048576LL;

        int64_t dx02 = wrap_delta(x0 - x2);
        int64_t dy02 = wrap_delta(y0 - y2);
        int64_t fm02 = lj_fmag(dx02, dy02);
        int64_t fx02 = ((fm02 * dx02 + 1073741824LL) >> 10) - 1048576LL;
        int64_t fy02 = ((fm02 * dy02 + 1073741824LL) >> 10) - 1048576LL;

        int64_t dx12 = wrap_delta(x1 - x2);
        int64_t dy12 = wrap_delta(y1 - y2);
        int64_t fm12 = lj_fmag(dx12, dy12);
        int64_t fx12 = ((fm12 * dx12 + 1073741824LL) >> 10) - 1048576LL;
        int64_t fy12 = ((fm12 * dy12 + 1073741824LL) >> 10) - 1048576LL;

        vx0 = clamp_v(vx0 + ((((fx01 + fx02) + 1048576LL) >> 6) - 16384LL));
        vy0 = clamp_v(vy0 + ((((fy01 + fy02) + 1048576LL) >> 6) - 16384LL));
        vx1 = clamp_v(vx1 + ((((-fx01 + fx12) + 1048576LL) >> 6) - 16384LL));
        vy1 = clamp_v(vy1 + ((((-fy01 + fy12) + 1048576LL) >> 6) - 16384LL));
        vx2 = clamp_v(vx2 + ((((-fx02 - fx12) + 1048576LL) >> 6) - 16384LL));
        vy2 = clamp_v(vy2 + ((((-fy02 - fy12) + 1048576LL) >> 6) - 16384LL));

        x0 = wrap_pos(x0 + (((vx0 + 1048576LL) >> 6) - 16384LL));
        y0 = wrap_pos(y0 + (((vy0 + 1048576LL) >> 6) - 16384LL));
        x1 = wrap_pos(x1 + (((vx1 + 1048576LL) >> 6) - 16384LL));
        y1 = wrap_pos(y1 + (((vy1 + 1048576LL) >> 6) - 16384LL));
        x2 = wrap_pos(x2 + (((vx2 + 1048576LL) >> 6) - 16384LL));
        y2 = wrap_pos(y2 + (((vy2 + 1048576LL) >> 6) - 16384LL));

        int64_t ke = (vx0 * vx0 + vy0 * vy0 + vx1 * vx1 + vy1 * vy1 + vx2 * vx2 + vy2 * vy2) >> 8;
        ke_acc = (ke_acc + ke) % 1000000007LL;
    }
    int64_t sh = ((x0 * 31LL + y0 * 17LL + x1 * 13LL + y1 * 7LL + x2 * 5LL + y2 * 3LL)
                 ^ ((vx0 + 4096LL) * 19LL + (vy1 + 4096LL) * 23LL + (vx2 + 4096LL) * 29LL))
                 & 1073741823LL;
    int64_t packed = (ke_acc << 30) | sh;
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
    const int64_t steps = 500000LL;
    int64_t s[8];
    int64_t x[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)md_worker(
                (void *)(intptr_t)(sid * 100000000LL + steps));
            s[sid] = (rv >> 30) & 1073741823LL;
            x[sid] = rv & 1073741823LL;
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(
                        &tids[j], NULL, md_worker,
                        (void *)(intptr_t)(sid * 100000000LL + steps)) != 0) {
                    return 91;
                }
            }
            for (int j = 0; j < batch; j++) {
                void *ret = NULL;
                if (pthread_join(tids[j], &ret) != 0) {
                    return 92;
                }
                int64_t rv = (int64_t)(intptr_t)ret;
                s[base + j] = (rv >> 30) & 1073741823LL;
                x[base + j] = rv & 1073741823LL;
            }
        }
    }
    int64_t s01 = (s[0] + s[1]) % 1000000007LL;
    int64_t s23 = (s[2] + s[3]) % 1000000007LL;
    int64_t s45 = (s[4] + s[5]) % 1000000007LL;
    int64_t s67 = (s[6] + s[7]) % 1000000007LL;
    int64_t energy_tree = ((s01 + s23) % 1000000007LL + (s45 + s67) % 1000000007LL) % 1000000007LL;
    int64_t hash_tree = ((x[0] ^ x[1]) ^ (x[2] ^ x[3])) ^ ((x[4] ^ x[5]) ^ (x[6] ^ x[7]));
    printf("SIM_MD_LJ_SHARDS=8 ENERGY=%lld HASH=%lld\n", (long long)energy_tree, (long long)hash_tree);
    return 0;
}
