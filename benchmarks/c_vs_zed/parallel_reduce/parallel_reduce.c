#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void *pr_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 100000000LL;
    int64_t iters = v % 100000000LL;
    int64_t x = ((sid + 1) * 104729LL + 31337LL) % 2147483647LL;
    int64_t sum = 0;
    int64_t xr = 0;
    for (int64_t i = 0; i < iters; i++) {
        x = (x * 1103515245LL + 12345LL) & 2147483647LL;
        int64_t val = (x & 1048575LL) - 524288LL;
        sum = (sum + val + 1000000007LL) % 1000000007LL;
        xr ^= (x & 1073741823LL);
    }
    int64_t packed = (sum << 30) | (xr & 1073741823LL);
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
    const int64_t iters = 3200000LL;
    int64_t s[8];
    int64_t x[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)pr_worker(
                (void *)(intptr_t)(sid * 100000000LL + iters));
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
                        &tids[j], NULL, pr_worker,
                        (void *)(intptr_t)(sid * 100000000LL + iters)) != 0) {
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
    /* Canonical balanced binary tree reduction across 8 shards */
    int64_t s01 = (s[0] + s[1]) % 1000000007LL;
    int64_t s23 = (s[2] + s[3]) % 1000000007LL;
    int64_t s45 = (s[4] + s[5]) % 1000000007LL;
    int64_t s67 = (s[6] + s[7]) % 1000000007LL;
    int64_t sum_tree = ((s01 + s23) % 1000000007LL + (s45 + s67) % 1000000007LL) % 1000000007LL;
    int64_t xor_tree = ((x[0] ^ x[1]) ^ (x[2] ^ x[3])) ^ ((x[4] ^ x[5]) ^ (x[6] ^ x[7]));
    printf("PAR_REDUCE_SHARDS=8 SUM=%lld XOR=%lld\n", (long long)sum_tree, (long long)xor_tree);
    return 0;
}
