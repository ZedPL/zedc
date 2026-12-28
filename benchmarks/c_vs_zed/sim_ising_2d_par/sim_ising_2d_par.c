#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t get_spin_bit(int64_t lo, int64_t hi, int64_t r, int64_t c) {
    if (r < 4) {
        return (lo >> (r * 8 + c)) & 1LL;
    }
    return (hi >> ((r - 4) * 8 + c)) & 1LL;
}

static int64_t ising_energy_shifted(int64_t lo, int64_t hi) {
    int64_t aligned_edges = 0;
    for (int64_t r = 0; r < 8; r++) {
        int64_t rd = (r + 1) & 7LL;
        for (int64_t c = 0; c < 8; c++) {
            int64_t cr = (c + 1) & 7LL;
            int64_t s = get_spin_bit(lo, hi, r, c);
            if (s == get_spin_bit(lo, hi, r, cr)) aligned_edges++;
            if (s == get_spin_bit(lo, hi, rd, c)) aligned_edges++;
        }
    }
    /* E = 256 - 2*aligned_edges (non-negative shifted Hamiltonian energy in [0, 256]) */
    return 256LL - 2LL * aligned_edges;
}

static void *ising_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 100000000LL;
    int64_t sweeps = v % 100000000LL;
    /* Staggered parallel-tempering Boltzmann thresholds scaled to 2^30 */
    int64_t thresh4 = 180000000LL + sid * 28000000LL;
    int64_t thresh8 = 30000000LL + sid * 12000000LL;
    int64_t rng = ((sid + 1) * 1664525LL + 1013904223LL) & 2147483647LL;
    /* Initial 8x8 spin lattice packed in two non-negative 32-bit words */
    int64_t lo = (0x5A3C9669LL ^ ((sid + 1) * 0x11111111LL)) & 0xFFFFFFFFLL;
    int64_t hi = (0xA5C36996LL ^ ((sid + 1) * 0x05050505LL)) & 0xFFFFFFFFLL;
    for (int64_t sw = 0; sw < sweeps; sw++) {
        for (int64_t parity = 0; parity < 2; parity++) {
            for (int64_t r = 0; r < 8; r++) {
                int64_t ru = (r + 7) & 7LL;
                int64_t rd = (r + 1) & 7LL;
                for (int64_t c = 0; c < 8; c++) {
                    if (((r + c) & 1LL) == parity) {
                        int64_t cl = (c + 7) & 7LL;
                        int64_t cr = (c + 1) & 7LL;
                        int64_t s = get_spin_bit(lo, hi, r, c);
                        int64_t nb = get_spin_bit(lo, hi, ru, c)
                                   + get_spin_bit(lo, hi, rd, c)
                                   + get_spin_bit(lo, hi, r, cl)
                                   + get_spin_bit(lo, hi, r, cr);
                        /* aligned = count of neighbors with same spin as s */
                        int64_t aligned = (s == 1) ? nb : (4 - nb);
                        rng = (rng * 1103515245LL + 12345LL) & 2147483647LL;
                        int64_t u = rng & 1073741823LL;
                        int64_t flip = 0;
                        if (aligned <= 2) {
                            flip = 1;
                        } else if (aligned == 3) {
                            if (u < thresh4) flip = 1;
                        } else {
                            if (u < thresh8) flip = 1;
                        }
                        if (flip == 1) {
                            if (r < 4) {
                                lo ^= (1LL << (r * 8 + c));
                            } else {
                                hi ^= (1LL << ((r - 4) * 8 + c));
                            }
                        }
                    }
                }
            }
        }
    }
    /* Compute exact Hamiltonian energy: E = 256 - 2*aligned_edges (shifted >= 0) */
    int64_t energy_shifted = ising_energy_shifted(lo, hi);
    int64_t lattice_hash = ((lo ^ hi) ^ (rng & 1073741823LL)) & 1073741823LL;
    int64_t packed = ((energy_shifted % 1000000007LL) << 30) | lattice_hash;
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
    const int64_t sweeps = 14000LL;
    int64_t s[8];
    int64_t x[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)ising_worker(
                (void *)(intptr_t)(sid * 100000000LL + sweeps));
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
                        &tids[j], NULL, ising_worker,
                        (void *)(intptr_t)(sid * 100000000LL + sweeps)) != 0) {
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
    printf("SIM_ISING_SHARDS=8 ENERGY=%lld MAG_HASH=%lld\n", (long long)energy_tree, (long long)hash_tree);
    return 0;
}
