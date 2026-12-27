#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int64_t MOD_P = 1000000007LL;
static const int64_t M30 = 1073741823LL;
static const int64_t M31 = 2147483647LL;

static void *sqlite_qe_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 100000000LL;
    int64_t iters = v % 100000000LL;
    /* Sharded SQLite WAL frame checksum + vectorized SELECT/WHERE/JOIN/GROUP-BY pipeline. */
    int64_t x = ((sid + 1) * 1234567LL + 41LL) % M31;
    int64_t wal_crc = (sid + 1) * 9973LL;
    int64_t r0 = 0, r1 = 0, r2 = 0, r3 = 0;
    int64_t min_rev = 1000000000LL;
    int64_t max_rev = 0;
    int64_t kept = 0;
    int64_t replayed = 0;

    for (int64_t i = 0; i < iters; i++) {
        x = (x * 1103515245LL + 12345LL) & M31;
        /* WAL frame validation & rolling checksum (1-in-256 corrupt frames rejected). */
        int64_t frame_word = (x >> 3) & 65535LL;
        int64_t is_corrupt = ((i & 255LL) == 255LL) ? 1LL : 0LL;
        if (!is_corrupt) {
            int64_t s1 = (wal_crc << 5) & M30;
            int64_t s2 = wal_crc >> 3;
            wal_crc = (s1 ^ s2 ^ frame_word) & M30;
            replayed += 1;
        }
        /* Vectorized SELECT region, SUM/MIN/MAX(rev) WHERE status==1 && qty>=2 GROUP BY region. */
        int64_t status = (x >> 19) & 1LL;
        int64_t qty = ((x >> 20) & 7LL) + 1LL;
        if (status == 1 && qty >= 2) {
            int64_t price = ((x >> 8) & 127LL) + 20LL;
            int64_t disc = (x >> 15) & 15LL;
            int64_t tier = 1LL + (((frame_word * 7LL + sid) >> 2) & 3LL);
            int64_t rev = qty * price * tier - disc;
            int64_t region = (x >> 23) & 3LL;
            if (region == 0) r0 = (r0 + rev) % MOD_P;
            else if (region == 1) r1 = (r1 + rev) % MOD_P;
            else if (region == 2) r2 = (r2 + rev) % MOD_P;
            else r3 = (r3 + rev) % MOD_P;
            if (rev < min_rev) min_rev = rev;
            if (rev > max_rev) max_rev = rev;
            kept += 1;
        }
    }
    int64_t q1 = (r0 * 31LL + r1) % MOD_P;
    int64_t q2 = (q1 * 31LL + r2) % MOD_P;
    int64_t q3 = (q2 * 31LL + r3) % MOD_P;
    int64_t query_hash = (q3 * 17LL + min_rev + max_rev + kept + replayed) % MOD_P;
    int64_t packed = (query_hash << 30) | (wal_crc & M30);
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
            results[sid] = (int64_t)(intptr_t)sqlite_qe_worker(
                (void *)(intptr_t)(sid * 100000000LL + iters));
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(
                        &tids[j], NULL, sqlite_qe_worker,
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
    int64_t wal_xor = 0;
    for (int i = 0; i < shards; i++) {
        int64_t hi = results[i] >> 30;
        int64_t lo = results[i] & M30;
        checksum = (checksum * 131LL + hi) % MOD_P;
        wal_xor ^= lo;
    }
    printf("SQLITE_QUERY_PAR shards=%d rows=%lld checksum=%lld wal_xor=%lld\n",
           shards, (long long)(shards * iters), (long long)checksum, (long long)wal_xor);
    return 0;
}
