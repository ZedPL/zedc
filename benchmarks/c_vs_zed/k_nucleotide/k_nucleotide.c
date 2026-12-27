#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t lcg_advance(int64_t seed, int64_t steps) {
    const int64_t M = 139968LL;
    int64_t a = 3877LL;
    int64_t c = 29573LL;
    int64_t ra = 1LL;
    int64_t rc = 0LL;
    int64_t k = steps;
    while (k > 0) {
        if ((k & 1LL) != 0) {
            ra = (ra * a) % M;
            rc = (rc * a + c) % M;
        }
        c = (a * c + c) % M;
        a = (a * a) % M;
        k >>= 1;
    }
    return (ra * seed + rc) % M;
}

static void *knuc_worker(void *arg) {
    int64_t sid = (int64_t)(intptr_t)arg;
    const int64_t chunk = 1000000LL;
    const int64_t total_n = 8LL * chunk;
    const int64_t lo = sid * chunk;
    const int64_t hi = lo + chunk;
    const int64_t read_end = (hi + 17LL < total_n) ? (hi + 17LL) : total_n;
    const int64_t span = read_end - lo;

    const int64_t MASK36 = 68719476735LL;
    const int64_t T12 = 11337487LL;
    const int64_t T18 = 46438350027LL;

    int64_t sd = lcg_advance(42LL, lo);
    int64_t key = 0;
    int64_t c3 = 0;
    int64_t c4 = 0;
    int64_t c6 = 0;
    int64_t c12 = 0;
    int64_t c18 = 0;

    for (int64_t i = 0; i < span; i++) {
        sd = (sd * 3877LL + 29573LL) % 139968LL;
        int64_t b = (sd < 42404LL) ? 0LL : (sd < 70116LL) ? 1LL : (sd < 97766LL) ? 2LL : 3LL;
        key = ((key << 2) | b) & MASK36;
        if (i >= 2 && i < chunk + 2 && (key & 63LL) == 43LL) c3++;
        if (i >= 3 && i < chunk + 3 && (key & 255LL) == 172LL) c4++;
        if (i >= 5 && i < chunk + 5 && (key & 4095LL) == 2767LL) c6++;
        if (i >= 11 && i < chunk + 11 && (key & 16777215LL) == T12) c12++;
        if (i >= 17 && i < chunk + 17 && key == T18) c18++;
    }

    int64_t packed = (c3 & 262143LL)
        | ((c4 & 65535LL) << 18)
        | ((c6 & 4095LL) << 34)
        | ((c12 & 255LL) << 46)
        | ((c18 & 63LL) << 54);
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
    int64_t results[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            results[sid] = (int64_t)(intptr_t)knuc_worker((void *)(intptr_t)sid);
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(&tids[j], NULL, knuc_worker, (void *)(intptr_t)sid) != 0) {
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
    int64_t t3 = 0, t4 = 0, t6 = 0, t12 = 0, t18 = 0;
    for (int i = 0; i < shards; i++) {
        int64_t r = results[i];
        t3 += r & 262143LL;
        t4 += (r >> 18) & 65535LL;
        t6 += (r >> 34) & 4095LL;
        t12 += (r >> 46) & 255LL;
        t18 += (r >> 54) & 63LL;
    }
    printf("KNUC_N=8000000 GGT=%lld GGTA=%lld GGTATT=%lld K12=%lld K18=%lld\n",
           (long long)t3, (long long)t4, (long long)t6, (long long)t12, (long long)t18);
    return 0;
}
