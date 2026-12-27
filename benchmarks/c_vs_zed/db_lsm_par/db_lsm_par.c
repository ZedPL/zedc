#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int64_t MOD_P = 1000000007LL;
static const int64_t M30 = 1073741823LL;
static const int64_t M31 = 2147483647LL;

static void *db_lsm_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 100000000LL;
    int64_t iters = v % 100000000LL;
    /* 240-bit double-hashed Bloom filter in 4x60-bit positive registers + L0/L1 compaction state. */
    int64_t b0 = 0, b1 = 0, b2 = 0, b3 = 0;
    int64_t l0_min = 65535LL, l0_max = 0;
    int64_t l1_min = 65535LL, l1_max = 0;
    int64_t l0_cnt = 0;
    int64_t comp_hash = (sid + 1) * 65521LL;
    int64_t bloom_digest = 0;
    int64_t x = ((sid + 1) * 7919LL + 104729LL) % M31;

    for (int64_t i = 0; i < iters; i++) {
        x = (x * 1103515245LL + 12345LL) & M31;
        int64_t key = (x >> 4) & 65535LL;
        int64_t is_write = (i & 3LL) == 0;
        if (is_write) {
            int64_t h1 = ((key * 2654435761LL + sid * 131LL) >> 12) & 255LL;
            int64_t h2 = ((key * 2246822519LL + sid * 997LL) >> 12) & 255LL;
            int64_t w1 = h1 >> 6;
            int64_t m1 = 1LL << (h1 % 60LL);
            int64_t w2 = h2 >> 6;
            int64_t m2 = 1LL << (h2 % 60LL);
            if (w1 == 0) b0 |= m1; else if (w1 == 1) b1 |= m1; else if (w1 == 2) b2 |= m1; else b3 |= m1;
            if (w2 == 0) b0 |= m2; else if (w2 == 1) b1 |= m2; else if (w2 == 2) b2 |= m2; else b3 |= m2;
            if (key < l0_min) l0_min = key;
            if (key > l0_max) l0_max = key;
            int64_t is_tomb = ((i & 31LL) == 0) ? 1LL : 0LL;
            l0_cnt += 1;
            if (l0_cnt >= 64) {
                /* L0 -> L1 sorted SSTable merge compaction with overlap & tombstone drop. */
                int64_t overlap = (l0_min <= l1_max && l1_min <= l0_max) ? 1LL : 0LL;
                if (l0_min < l1_min) l1_min = l0_min;
                if (l0_max > l1_max) l1_max = l0_max;
                comp_hash = (comp_hash * 31LL + l1_min + l1_max + overlap * 97LL + is_tomb) % MOD_P;
                l0_min = 65535LL;
                l0_max = 0;
                l0_cnt = 0;
                if ((i & 4095LL) == 0) {
                    b0 = 0; b1 = 0; b2 = 0; b3 = 0;
                }
            }
        } else {
            /* Point probe through Bloom filter -> L0/L1 range check. */
            int64_t h1 = ((key * 2654435761LL + sid * 131LL) >> 12) & 255LL;
            int64_t h2 = ((key * 2246822519LL + sid * 997LL) >> 12) & 255LL;
            int64_t w1 = h1 >> 6;
            int64_t m1 = 1LL << (h1 % 60LL);
            int64_t w2 = h2 >> 6;
            int64_t m2 = 1LL << (h2 % 60LL);
            int64_t r1 = (w1 == 0) ? (b0 & m1) : (w1 == 1) ? (b1 & m1) : (w1 == 2) ? (b2 & m1) : (b3 & m1);
            int64_t r2 = (w2 == 0) ? (b0 & m2) : (w2 == 1) ? (b1 & m2) : (w2 == 2) ? (b2 & m2) : (b3 & m2);
            int64_t may_exist = (r1 != 0 && r2 != 0) ? 1LL : 0LL;
            int64_t in_range = (may_exist && ((key >= l0_min && key <= l0_max) || (key >= l1_min && key <= l1_max))) ? 1LL : 0LL;
            comp_hash = (comp_hash * 17LL + may_exist * 7LL + in_range * 29LL + (key & 255LL)) % MOD_P;
            bloom_digest = (bloom_digest ^ (((may_exist << 16) + (in_range << 8) + (key & 255LL)) & M30)) & M30;
        }
    }
    int64_t packed = (comp_hash << 30) | (bloom_digest & M30);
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
            results[sid] = (int64_t)(intptr_t)db_lsm_worker(
                (void *)(intptr_t)(sid * 100000000LL + iters));
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(
                        &tids[j], NULL, db_lsm_worker,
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
    int64_t bloom_xor = 0;
    for (int i = 0; i < shards; i++) {
        int64_t hi = results[i] >> 30;
        int64_t lo = results[i] & M30;
        checksum = (checksum * 131LL + hi) % MOD_P;
        bloom_xor ^= lo;
    }
    printf("DB_LSM_PAR shards=%d ops=%lld checksum=%lld bloom_xor=%lld\n",
           shards, (long long)(shards * iters), (long long)checksum, (long long)bloom_xor);
    return 0;
}
