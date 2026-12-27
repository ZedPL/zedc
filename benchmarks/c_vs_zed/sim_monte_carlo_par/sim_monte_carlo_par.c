#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void *mc_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 100000000LL;
    int64_t paths = v % 100000000LL;
    int64_t rng = ((sid + 1) * 2654435761LL + 1013904223LL) & 2147483647LL;
    int64_t payoff_sum = 0;
    int64_t hits = 0;
    int64_t h = ((sid + 1) * 1315423911LL) & 1073741823LL;
    const int64_t s0 = 1048576LL;       /* 100.0 in Q20 fixed-point */
    const int64_t strike = 1069547LL;   /* 102.0 */
    const int64_t barrier = 1384120LL;  /* 132.0 knock-out barrier */
    for (int64_t p = 0; p < paths; p++) {
        int64_t s = s0;
        int64_t knocked = 0;
        for (int64_t step = 0; step < 8; step++) {
            rng = (rng * 1103515245LL + 12345LL) & 2147483647LL;
            int64_t u1 = (rng >> 15) & 65535LL;
            rng = (rng * 1103515245LL + 12345LL) & 2147483647LL;
            int64_t u2 = (rng >> 15) & 65535LL;
            int64_t dz = u1 - u2;
            int64_t mul = 1051197LL + dz * 2LL;
            s = (s * mul) >> 20;
            if (s < 16384LL) s = 16384LL;
            if (s >= barrier) knocked = 1;
        }
        int64_t pay = 0;
        if (knocked == 0 && s > strike) {
            pay = s - strike;
            hits++;
        }
        payoff_sum = (payoff_sum + pay) % 1000000007LL;
        h = (h ^ ((s & 1073741823LL) + pay)) & 1073741823LL;
    }
    int64_t hash_out = (h ^ (hits * 2654435761LL)) & 1073741823LL;
    int64_t packed = (payoff_sum << 30) | hash_out;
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
    const int64_t paths = 400000LL;
    int64_t s[8];
    int64_t x[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)mc_worker(
                (void *)(intptr_t)(sid * 100000000LL + paths));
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
                        &tids[j], NULL, mc_worker,
                        (void *)(intptr_t)(sid * 100000000LL + paths)) != 0) {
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
    int64_t payoff_tree = ((s01 + s23) % 1000000007LL + (s45 + s67) % 1000000007LL) % 1000000007LL;
    int64_t xor_tree = ((x[0] ^ x[1]) ^ (x[2] ^ x[3])) ^ ((x[4] ^ x[5]) ^ (x[6] ^ x[7]));
    printf("SIM_MC_SHARDS=8 PAYOFF=%lld HASH=%lld\n", (long long)payoff_tree, (long long)xor_tree);
    return 0;
}
