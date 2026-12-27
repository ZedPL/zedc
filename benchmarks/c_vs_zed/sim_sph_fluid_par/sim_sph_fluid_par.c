#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t clamp_v(int64_t v) {
    if (v > 2048LL) return 2048LL;
    if (v < -2048LL) return -2048LL;
    return v;
}

static void *sph_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 100000000LL;
    int64_t steps = v % 100000000LL;
    int64_t x0 = 900LL + sid * 113LL;
    int64_t y0 = 2600LL + sid * 71LL;
    int64_t vx0 = 80LL + sid * 19LL;
    int64_t vy0 = -40LL + sid * 11LL;
    int64_t x1 = 2100LL + sid * 83LL;
    int64_t y1 = 2200LL + sid * 59LL;
    int64_t vx1 = -60LL + sid * 13LL;
    int64_t vy1 = 50LL - sid * 17LL;
    int64_t x2 = 1500LL + sid * 97LL;
    int64_t y2 = 1400LL + sid * 67LL;
    int64_t vx2 = 30LL - sid * 15LL;
    int64_t vy2 = -20LL + sid * 23LL;
    int64_t rho_acc = 0;
    for (int64_t t = 0; t < steps; t++) {
        int64_t dx01 = x0 - x1;
        int64_t dy01 = y0 - y1;
        int64_t dx02 = x0 - x2;
        int64_t dy02 = y0 - y2;
        int64_t dx12 = x1 - x2;
        int64_t dy12 = y1 - y2;

        int64_t r2_01 = (dx01 * dx01 + dy01 * dy01) >> 10;
        int64_t r2_02 = (dx02 * dx02 + dy02 * dy02) >> 10;
        int64_t r2_12 = (dx12 * dx12 + dy12 * dy12) >> 10;

        int64_t d01 = (r2_01 < 4096LL) ? (4096LL - r2_01) : 0LL;
        int64_t d02 = (r2_02 < 4096LL) ? (4096LL - r2_02) : 0LL;
        int64_t d12 = (r2_12 < 4096LL) ? (4096LL - r2_12) : 0LL;

        /* Pass 1: Poly6 density summation */
        int64_t w01 = (((d01 * d01) >> 12) * d01) >> 12;
        int64_t w02 = (((d02 * d02) >> 12) * d02) >> 12;
        int64_t w12 = (((d12 * d12) >> 12) * d12) >> 12;
        int64_t rho0 = 1024LL + w01 + w02;
        int64_t rho1 = 1024LL + w01 + w12;
        int64_t rho2 = 1024LL + w02 + w12;

        /* Tait linear EOS pressure */
        int64_t p0 = (rho0 > 1200LL) ? (rho0 - 1200LL) * 3LL : 0LL;
        int64_t p1 = (rho1 > 1200LL) ? (rho1 - 1200LL) * 3LL : 0LL;
        int64_t p2 = (rho2 > 1200LL) ? (rho2 - 1200LL) * 3LL : 0LL;

        /* Pass 2: Spiky pressure gradient + Laplacian viscosity */
        int64_t pt01 = ((p0 + p1) * d01) >> 12;
        int64_t pt02 = ((p0 + p2) * d02) >> 12;
        int64_t pt12 = ((p1 + p2) * d12) >> 12;

        int64_t fx01 = (((pt01 * dx01 + 1073741824LL) >> 10) - 1048576LL)
                     + ((((vx1 - vx0) * d01 + 1073741824LL) >> 15) - 32768LL);
        int64_t fy01 = (((pt01 * dy01 + 1073741824LL) >> 10) - 1048576LL)
                     + ((((vy1 - vy0) * d01 + 1073741824LL) >> 15) - 32768LL);
        int64_t fx02 = (((pt02 * dx02 + 1073741824LL) >> 10) - 1048576LL)
                     + ((((vx2 - vx0) * d02 + 1073741824LL) >> 15) - 32768LL);
        int64_t fy02 = (((pt02 * dy02 + 1073741824LL) >> 10) - 1048576LL)
                     + ((((vy2 - vy0) * d02 + 1073741824LL) >> 15) - 32768LL);
        int64_t fx12 = (((pt12 * dx12 + 1073741824LL) >> 10) - 1048576LL)
                     + ((((vx2 - vx1) * d12 + 1073741824LL) >> 15) - 32768LL);
        int64_t fy12 = (((pt12 * dy12 + 1073741824LL) >> 10) - 1048576LL)
                     + ((((vy2 - vy1) * d12 + 1073741824LL) >> 15) - 32768LL);

        /* Pass 3: Symplectic Euler + gravity + damped wall reflection on [0, 4096]^2 */
        vx0 = clamp_v(vx0 + (((fx01 + fx02 + 1048576LL) >> 6) - 16384LL));
        vy0 = clamp_v(vy0 + (((fy01 + fy02 - 32LL + 1048576LL) >> 6) - 16384LL));
        vx1 = clamp_v(vx1 + (((-fx01 + fx12 + 1048576LL) >> 6) - 16384LL));
        vy1 = clamp_v(vy1 + (((-fy01 + fy12 - 32LL + 1048576LL) >> 6) - 16384LL));
        vx2 = clamp_v(vx2 + (((-fx02 - fx12 + 1048576LL) >> 6) - 16384LL));
        vy2 = clamp_v(vy2 + (((-fy02 - fy12 - 32LL + 1048576LL) >> 6) - 16384LL));

        x0 += ((vx0 + 1048576LL) >> 6) - 16384LL;
        y0 += ((vy0 + 1048576LL) >> 6) - 16384LL;
        x1 += ((vx1 + 1048576LL) >> 6) - 16384LL;
        y1 += ((vy1 + 1048576LL) >> 6) - 16384LL;
        x2 += ((vx2 + 1048576LL) >> 6) - 16384LL;
        y2 += ((vy2 + 1048576LL) >> 6) - 16384LL;

        if (x0 < 0LL) { x0 = 0LL; vx0 = -(((vx0 * 3LL + 1048576LL) >> 2) - 262144LL); }
        else if (x0 > 4096LL) { x0 = 4096LL; vx0 = -(((vx0 * 3LL + 1048576LL) >> 2) - 262144LL); }
        if (y0 < 0LL) { y0 = 0LL; vy0 = -(((vy0 * 3LL + 1048576LL) >> 2) - 262144LL); }
        else if (y0 > 4096LL) { y0 = 4096LL; vy0 = -(((vy0 * 3LL + 1048576LL) >> 2) - 262144LL); }

        if (x1 < 0LL) { x1 = 0LL; vx1 = -(((vx1 * 3LL + 1048576LL) >> 2) - 262144LL); }
        else if (x1 > 4096LL) { x1 = 4096LL; vx1 = -(((vx1 * 3LL + 1048576LL) >> 2) - 262144LL); }
        if (y1 < 0LL) { y1 = 0LL; vy1 = -(((vy1 * 3LL + 1048576LL) >> 2) - 262144LL); }
        else if (y1 > 4096LL) { y1 = 4096LL; vy1 = -(((vy1 * 3LL + 1048576LL) >> 2) - 262144LL); }

        if (x2 < 0LL) { x2 = 0LL; vx2 = -(((vx2 * 3LL + 1048576LL) >> 2) - 262144LL); }
        else if (x2 > 4096LL) { x2 = 4096LL; vx2 = -(((vx2 * 3LL + 1048576LL) >> 2) - 262144LL); }
        if (y2 < 0LL) { y2 = 0LL; vy2 = -(((vy2 * 3LL + 1048576LL) >> 2) - 262144LL); }
        else if (y2 > 4096LL) { y2 = 4096LL; vy2 = -(((vy2 * 3LL + 1048576LL) >> 2) - 262144LL); }

        rho_acc = (rho_acc + rho0 + rho1 + rho2) % 1000000007LL;
    }
    int64_t sh = ((x0 * 31LL + y0 * 17LL + x1 * 13LL + y1 * 7LL + x2 * 5LL + y2 * 3LL)
                 ^ ((vx0 + 4096LL) * 19LL + (vy1 + 4096LL) * 23LL + (vx2 + 4096LL) * 29LL))
                 & 1073741823LL;
    int64_t packed = (rho_acc << 30) | sh;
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
    const int64_t steps = 700000LL;
    int64_t s[8];
    int64_t x[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)sph_worker(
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
                        &tids[j], NULL, sph_worker,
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
    int64_t rho_tree = ((s01 + s23) % 1000000007LL + (s45 + s67) % 1000000007LL) % 1000000007LL;
    int64_t hash_tree = ((x[0] ^ x[1]) ^ (x[2] ^ x[3])) ^ ((x[4] ^ x[5]) ^ (x[6] ^ x[7]));
    printf("SIM_SPH_SHARDS=8 RHO_SUM=%lld HASH=%lld\n", (long long)rho_tree, (long long)hash_tree);
    return 0;
}
