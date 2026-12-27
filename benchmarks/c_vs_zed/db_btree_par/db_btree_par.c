#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int64_t MOD_P = 1000000007LL;
static const int64_t M30 = 1073741823LL;
static const int64_t M31 = 2147483647LL;

static void *db_btree_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 100000000LL;
    int64_t iters = v % 100000000LL;
    int64_t x = ((sid + 1) * 104729LL + 97LL) % M31;
    int64_t k0 = sid * 65536LL + 100LL;
    int64_t k1 = sid * 65536LL + 200LL;
    int64_t k2 = sid * 65536LL + 300LL;
    int64_t k3 = sid * 65536LL + 400LL;
    int64_t fill = 4;
    int64_t splits = 0;
    int64_t tree_hash = (sid + 1) * 31337LL;
    int64_t range_digest = 0;
    for (int64_t i = 0; i < iters; i++) {
        x = (x * 1103515245LL + 12345LL) & M31;
        int64_t key = sid * 65536LL + (x & 65535LL);
        int64_t val = ((x >> 16) & 4095LL) + 1LL;
        int64_t nk0 = k0, nk1 = k1, nk2 = k2, nk3 = k3;
        if (key < k0) {
            nk3 = k2; nk2 = k1; nk1 = k0; nk0 = key;
        } else if (key < k1) {
            nk3 = k2; nk2 = k1; nk1 = key;
        } else if (key < k2) {
            nk3 = k2; nk2 = key;
        } else if (key < k3) {
            nk3 = key;
        }
        int64_t nfill = fill + 1;
        if (nfill >= 8) {
            splits += 1;
            int64_t med = nk2;
            nk0 = med;
            nk1 = nk3;
            nk2 = nk3 + 17LL;
            nk3 = nk3 + 37LL;
            nfill = 2;
            tree_hash = (tree_hash * 31LL + (med & 65535LL) + splits) % MOD_P;
        }
        k0 = nk0; k1 = nk1; k2 = nk2; k3 = nk3; fill = nfill;
        int64_t probe = sid * 65536LL + ((x >> 4) & 65535LL);
        int64_t hit = (probe <= k1)
            ? ((probe == k0 || probe == k1) ? 1LL : 0LL)
            : ((probe == k2 || probe == k3) ? 1LL : 0LL);
        int64_t lo = probe - 256LL;
        int64_t hi = probe + 256LL;
        int64_t rsum = 0;
        if (k0 >= lo && k0 <= hi) rsum += (k0 & 1023LL) + val;
        if (k1 >= lo && k1 <= hi) rsum += (k1 & 1023LL) + val;
        if (k2 >= lo && k2 <= hi) rsum += (k2 & 1023LL) + val;
        if (k3 >= lo && k3 <= hi) rsum += (k3 & 1023LL) + val;
        tree_hash = (tree_hash * 17LL + hit * 97LL + (rsum & 4095LL)) % MOD_P;
        range_digest = (range_digest ^ ((rsum + (k0 & 255LL)) & M30)) & M30;
    }
    int64_t packed = (tree_hash << 30) | (range_digest & M30);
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
    const int64_t iters = 1000000LL;
    int64_t results[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            results[sid] = (int64_t)(intptr_t)db_btree_worker(
                (void *)(intptr_t)(sid * 100000000LL + iters));
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(
                        &tids[j], NULL, db_btree_worker,
                        (void *)(intptr_t)(sid * 100000000LL + iters)) != 0) {
                    return 91;
                }
            }
            for (int j = 0; j < batch; j++) {
                void *ret = NULL;
                if (pthread_join(tids[j], &ret) != 0) {
                    return 92;
                }
                results[base + j] = (int64_t)(intptr_t)ret;
            }
        }
    }
    int64_t checksum = 0;
    int64_t range_xor = 0;
    for (int i = 0; i < shards; i++) {
        int64_t hi = results[i] >> 30;
        int64_t lo = results[i] & M30;
        checksum = (checksum * 131LL + hi) % MOD_P;
        range_xor ^= lo;
    }
    printf("DB_BTREE_PAR shards=%d ops=%lld checksum=%lld range_xor=%lld\n",
           shards, (long long)(shards * iters), (long long)checksum, (long long)range_xor);
    return 0;
}
