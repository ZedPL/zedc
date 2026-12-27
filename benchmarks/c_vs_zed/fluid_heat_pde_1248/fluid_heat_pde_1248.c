#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t f64_quant(double v) {
    double sc = v * 1000000.0;
    if (sc < -1.0e12) sc = -1.0e12;
    if (sc > 1.0e12) sc = 1.0e12;
    return (int64_t)sc;
}

/* Coupled 2D Heat-Equation Red-Black SOR (2x2 interior block) + 3D Fluid MAC-cell
 * advection-diffusion & pressure-projection relaxation across deterministic domain cells. */
static void *pde_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 1000000LL;
    int64_t blocks = v % 1000000LL;

    double omega = 1.45;
    double one_m_omega = 1.0 - omega;
    double nu = 0.08;
    double dt = 0.05;
    double beta = 0.12;

    int64_t hash = 0;
    int64_t energy_acc = 0;

    for (int64_t blk = 0; blk < blocks; blk++) {
        int64_t gx = (blk + sid * 37LL) & 31LL;
        int64_t gy = ((blk >> 5) + sid * 13LL) & 31LL;
        int64_t gz = (sid + (blk & 7LL)) & 7LL;

        /* Boundary Dirichlet temperatures for 2D heat block */
        double b_top = 1.0 + 0.05 * (double)gx;
        double b_bot = 0.2 + 0.03 * (double)gy;
        double b_lft = 0.5 + 0.04 * (double)gz;
        double b_rgt = 0.8 + 0.02 * (double)((gx + gy) & 15LL);

        /* 2x2 2D Heat interior cells */
        double t00 = 0.25 * (b_top + b_lft);
        double t01 = 0.25 * (b_top + b_rgt);
        double t10 = 0.25 * (b_bot + b_lft);
        double t11 = 0.25 * (b_bot + b_rgt);

        /* 3D Fluid MAC-cell state (u, v, w, p) */
        double u = 0.15 * (double)((gx & 7LL) - 3LL);
        double vf = 0.12 * (double)((gy & 7LL) - 3LL);
        double w = 0.10 * (double)((gz & 7LL) - 3LL);
        double p = 0.05 * (double)((gx + gy + gz) & 7LL);

        for (int64_t step = 0; step < 64; step++) {
            /* 2D Heat PDE: Red-Black SOR sweep */
            double gs00 = 0.25 * (b_top + b_lft + t01 + t10);
            t00 = one_m_omega * t00 + omega * gs00;
            double gs11 = 0.25 * (b_bot + b_rgt + t01 + t10);
            t11 = one_m_omega * t11 + omega * gs11;
            double gs01 = 0.25 * (b_top + b_rgt + t00 + t11);
            t01 = one_m_omega * t01 + omega * gs01;
            double gs10 = 0.25 * (b_bot + b_lft + t00 + t11);
            t10 = one_m_omega * t10 + omega * gs10;

            /* 3D Fluid PDE: advection-diffusion + buoyancy + pressure projection */
            double t_avg = 0.25 * (t00 + t01 + t10 + t11);
            double lap_u = (b_rgt - b_lft) * 0.25 - 0.5 * u;
            double lap_v = (b_top - b_bot) * 0.25 - 0.5 * vf;
            double lap_w = (t01 - t10) * 0.5 - 0.5 * w;
            double u1 = u + dt * (nu * lap_u - 0.25 * u * (u - vf) - 0.1 * p);
            double v1 = vf + dt * (nu * lap_v - 0.25 * vf * (vf - w) + beta * t_avg);
            double w1 = w + dt * (nu * lap_w - 0.25 * w * (w - u));
            double div3 = (u1 - u) + (v1 - vf) + (w1 - w);
            double p1 = 0.92 * p - 0.35 * div3;
            u = u1 - 0.15 * div3;
            vf = v1 - 0.15 * div3;
            w = w1 - 0.15 * div3;
            p = p1;
        }

        double thermal_e = t00 + t01 + t10 + t11;
        double kinetic_e = 0.5 * (u * u + vf * vf + w * w) + sqrt(p * p + 1.0e-12);
        int64_t q1 = f64_quant(thermal_e);
        int64_t q2 = f64_quant(kinetic_e);
        int64_t q = q1 + q2 * 7LL;
        hash = (hash * 31LL + (q % 1000000007LL) + 1000000007LL) % 1000000007LL;
        energy_acc = (energy_acc + ((q1 + q2) & 65535LL)) & 1073741823LL;
    }

    int64_t packed = (hash << 30) | (energy_acc & 1073741823LL);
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
    const int64_t blocks = 12000;
    int64_t hashes[8];
    int64_t energies[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)pde_worker(
                (void *)(intptr_t)(sid * 1000000LL + blocks));
            hashes[sid] = (rv >> 30) & 1073741823LL;
            energies[sid] = rv & 1073741823LL;
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(
                        &tids[j], NULL, pde_worker,
                        (void *)(intptr_t)(sid * 1000000LL + blocks)) != 0) {
                    return 91;
                }
            }
            for (int j = 0; j < batch; j++) {
                void *ret = NULL;
                if (pthread_join(tids[j], &ret) != 0) {
                    return 92;
                }
                int64_t rv = (int64_t)(intptr_t)ret;
                hashes[base + j] = (rv >> 30) & 1073741823LL;
                energies[base + j] = rv & 1073741823LL;
            }
        }
    }
    int64_t total_hash = 0;
    int64_t total_energy = 0;
    for (int i = 0; i < shards; i++) {
        total_hash = (total_hash * 131LL + hashes[i]) % 1000000007LL;
        total_energy = (total_energy + energies[i]) % 1000000007LL;
    }
    printf("FLUID_HEAT_PDE_1248 SHARDS=8 ENERGY=%lld HASH=%lld\n",
           (long long)total_energy, (long long)total_hash);
    return 0;
}
