#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int64_t MOD_P = 1000000007LL;
static const int64_t M30 = 1073741823LL;
static const int64_t M31 = 2147483647LL;

static void *db_hash_join_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 100000000LL;
    int64_t iters = v % 100000000LL;
    /* Build phase: 8-slot open-addressing hash table for partition sid. */
    int64_t base = sid * 16LL;
    int64_t hk0 = base + 0,  hv0 = (sid + 1) * 13LL + 5LL;
    int64_t hk1 = base + 3,  hv1 = (sid + 1) * 17LL + 7LL;
    int64_t hk2 = base + 5,  hv2 = (sid + 1) * 19LL + 11LL;
    int64_t hk3 = base + 6,  hv3 = (sid + 1) * 23LL + 13LL;
    int64_t hk4 = base + 9,  hv4 = (sid + 1) * 29LL + 17LL;
    int64_t hk5 = base + 10, hv5 = (sid + 1) * 31LL + 19LL;
    int64_t hk6 = base + 12, hv6 = (sid + 1) * 37LL + 23LL;
    int64_t hk7 = base + 15, hv7 = (sid + 1) * 41LL + 29LL;

    /* Probe + 4-group SUM aggregation phase. */
    int64_t x = ((sid + 1) * 265443576LL + 31337LL) % M31;
    int64_t g0 = 0, g1 = 0, g2 = 0, g3 = 0;
    int64_t matched = 0;
    int64_t probe_digest = 0;
    for (int64_t i = 0; i < iters; i++) {
        x = (x * 1103515245LL + 12345LL) & M31;
        int64_t fkey = base + ((x >> 4) & 15LL);
        int64_t qty = ((x >> 8) & 7LL) + 1LL;
        int64_t price = ((x >> 11) & 127LL) + 10LL;
        int64_t slot = ((fkey * 2654435761LL) >> 29) & 7LL;
        int64_t dval = 0;
        for (int64_t step = 0; step < 3; step++) {
            int64_t s = (slot + step) & 7LL;
            int64_t sk = (s == 0) ? hk0 : (s == 1) ? hk1 : (s == 2) ? hk2 : (s == 3) ? hk3
                       : (s == 4) ? hk4 : (s == 5) ? hk5 : (s == 6) ? hk6 : hk7;
            if (sk == fkey && dval == 0) {
                dval = (s == 0) ? hv0 : (s == 1) ? hv1 : (s == 2) ? hv2 : (s == 3) ? hv3
                     : (s == 4) ? hv4 : (s == 5) ? hv5 : (s == 6) ? hv6 : hv7;
            }
        }
        if (dval != 0) {
            int64_t rev = (qty * price + dval) & 65535LL;
            int64_t grp = fkey & 3LL;
            if (grp == 0) g0 = (g0 + rev) % MOD_P;
            else if (grp == 1) g1 = (g1 + rev) % MOD_P;
            else if (grp == 2) g2 = (g2 + rev) % MOD_P;
            else g3 = (g3 + rev) % MOD_P;
            matched += 1;
            probe_digest = (probe_digest ^ ((rev + matched) & M30)) & M30;
        }
    }
    int64_t agg_hash = ((((g0 * 31LL + g1) % MOD_P) * 31LL + g2) % MOD_P * 31LL + g3 + matched) % MOD_P;
    int64_t packed = (agg_hash << 30) | (probe_digest & M30);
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
    const int parts = 8;
    const int64_t iters = 1000000LL;
    int64_t results[8];
    if (nt == 1) {
        for (int sid = 0; sid < parts; sid++) {
            results[sid] = (int64_t)(intptr_t)db_hash_join_worker(
                (void *)(intptr_t)(sid * 100000000LL + iters));
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < parts; base += nt) {
            int batch = (base + nt <= parts) ? nt : (parts - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(
                        &tids[j], NULL, db_hash_join_worker,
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
    int64_t agg_xor = 0;
    for (int i = 0; i < parts; i++) {
        int64_t hi = results[i] >> 30;
        int64_t lo = results[i] & M30;
        checksum = (checksum * 131LL + hi) % MOD_P;
        agg_xor ^= lo;
    }
    printf("DB_HASH_JOIN_PAR parts=%d probes=%lld checksum=%lld agg_xor=%lld\n",
           parts, (long long)(parts * iters), (long long)checksum, (long long)agg_xor);
    return 0;
}
