/*
 * Monte Carlo Path Tracer Benchmark (C99 Reference)
 *
 * Cornell-box room with ceiling area light + diffuse, mirror-metallic, and
 * dielectric glass spheres, iterative multi-bounce Russian-roulette path
 * tracing (up to 6 bounces), deterministic SplitMix64/xorshift64* PRNG,
 * gamma-encoded RGB accumulation, and deterministic summary checksum.
 *
 * Build: gcc -std=c99 -O3 -march=native -ffp-contract=off pathtracer.c -lm -o pathtracer_c
 * Run:   ./pathtracer_c [scale]   (default scale=1: 48x36 @ 8 spp; scale=8: 48x36 @ 64 spp)
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define NUM_SPHERES 10
#define MAX_BOUNCES 6
#define INF_DIST 1.0e20
#define PI_VAL 3.14159265358979323846

#define MASK28 268435455LL
#define MASK31 2147483647LL
#define MASK56 72057594037927935LL

/* Lower 56 bits of SplitMix64 / xorshift64* multipliers split entering 28-bit limbs */
#define WEYL56  15338343137760079LL
#define M1_HI   161142032LL
#define M1_LO   192167245LL
#define M2_HI   119604754LL
#define M2_LO   164654239LL
#define STAR_HI 73353492LL
#define STAR_LO 258792733LL

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double cx[NUM_SPHERES];
    double cy[NUM_SPHERES];
    double cz[NUM_SPHERES];
    double rad[NUM_SPHERES];
    double er[NUM_SPHERES];
    double eg[NUM_SPHERES];
    double eb[NUM_SPHERES];
    double cr[NUM_SPHERES];
    double cg[NUM_SPHERES];
    double cb[NUM_SPHERES];
    int mat[NUM_SPHERES]; /* 0 = diffuse, 1 = mirror-metallic, 2 = dielectric glass */
} Scene;

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 v3_add(Vec3 a, Vec3 b) {
    return v3(a.x + b.x, a.y + b.y, a.z + b.z);
}

static inline Vec3 v3_sub(Vec3 a, Vec3 b) {
    return v3(a.x - b.x, a.y - b.y, a.z - b.z);
}

static inline Vec3 v3_scale(Vec3 a, double s) {
    return v3(a.x * s, a.y * s, a.z * s);
}

static inline Vec3 v3_mul(Vec3 a, Vec3 b) {
    return v3(a.x * b.x, a.y * b.y, a.z * b.z);
}

static inline double v3_dot(Vec3 a, Vec3 b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

static inline Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    );
}

static inline Vec3 v3_norm(Vec3 a) {
    double len = sqrt(v3_dot(a, a));
    if (len <= 1.0e-12) {
        return v3(0.0, 0.0, 0.0);
    }
    return v3_scale(a, 1.0 / len);
}

static inline double clamp01(double x) {
    if (x < 0.0) return 0.0;
    if (x > 1.0) return 1.0;
    return x;
}

static inline double max3(double a, double b, double c) {
    double m = (a > b) ? a : b;
    return (m > c) ? m : c;
}

static inline int64_t mul_mod56(int64_t a, int64_t b_hi, int64_t b_lo) {
    int64_t a_lo = a & MASK28;
    int64_t a_hi = (a >> 28) & MASK28;
    int64_t lo = a_lo * b_lo;
    int64_t mid = (a_lo * b_hi + a_hi * b_lo) & MASK28;
    return (lo + (mid << 28)) & MASK56;
}

static inline int64_t splitmix56(int64_t seed) {
    int64_t s = (seed + WEYL56) & MASK56;
    int64_t z1 = s ^ (s >> 27);
    int64_t z2 = mul_mod56(z1, M1_HI, M1_LO);
    int64_t z3 = z2 ^ (z2 >> 25);
    int64_t z4 = mul_mod56(z3, M2_HI, M2_LO);
    int64_t z5 = z4 ^ (z4 >> 27);
    return (z5 == 0) ? 1LL : z5;
}

static inline int64_t xorshift56_next(int64_t s) {
    int64_t x1 = s ^ (s >> 12);
    int64_t x2 = (x1 ^ ((x1 & MASK31) << 25)) & MASK56;
    int64_t x3 = x2 ^ (x2 >> 27);
    return (x3 == 0) ? 1LL : x3;
}

static inline double xorshift56_unit(int64_t s) {
    int64_t mixed = mul_mod56(s, STAR_HI, STAR_LO);
    return (double)(mixed >> 24) / 4294967296.0;
}

static void init_scene(Scene *sc) {
    /* 0: Left wall (red diffuse) */
    sc->cx[0] = -1002.6; sc->cy[0] = 0.0; sc->cz[0] = -4.0; sc->rad[0] = 1000.0;
    sc->er[0] = 0.0; sc->eg[0] = 0.0; sc->eb[0] = 0.0;
    sc->cr[0] = 0.78; sc->cg[0] = 0.22; sc->cb[0] = 0.18; sc->mat[0] = 0;

    /* 1: Right wall (green diffuse) */
    sc->cx[1] = 1002.6; sc->cy[1] = 0.0; sc->cz[1] = -4.0; sc->rad[1] = 1000.0;
    sc->er[1] = 0.0; sc->eg[1] = 0.0; sc->eb[1] = 0.0;
    sc->cr[1] = 0.20; sc->cg[1] = 0.72; sc->cb[1] = 0.26; sc->mat[1] = 0;

    /* 2: Back wall (warm white diffuse) */
    sc->cx[2] = 0.0; sc->cy[2] = 0.0; sc->cz[2] = -1007.2; sc->rad[2] = 1000.0;
    sc->er[2] = 0.0; sc->eg[2] = 0.0; sc->eb[2] = 0.0;
    sc->cr[2] = 0.76; sc->cg[2] = 0.75; sc->cb[2] = 0.73; sc->mat[2] = 0;

    /* 3: Front wall behind camera (dark diffuse) */
    sc->cx[3] = 0.0; sc->cy[3] = 0.0; sc->cz[3] = 1003.2; sc->rad[3] = 1000.0;
    sc->er[3] = 0.0; sc->eg[3] = 0.0; sc->eb[3] = 0.0;
    sc->cr[3] = 0.15; sc->cg[3] = 0.15; sc->cb[3] = 0.16; sc->mat[3] = 0;

    /* 4: Floor (white diffuse) */
    sc->cx[4] = 0.0; sc->cy[4] = -1002.0; sc->cz[4] = -4.0; sc->rad[4] = 1000.0;
    sc->er[4] = 0.0; sc->eg[4] = 0.0; sc->eb[4] = 0.0;
    sc->cr[4] = 0.76; sc->cg[4] = 0.75; sc->cb[4] = 0.73; sc->mat[4] = 0;

    /* 5: Ceiling (white diffuse) */
    sc->cx[5] = 0.0; sc->cy[5] = 1002.2; sc->cz[5] = -4.0; sc->rad[5] = 1000.0;
    sc->er[5] = 0.0; sc->eg[5] = 0.0; sc->eb[5] = 0.0;
    sc->cr[5] = 0.76; sc->cg[5] = 0.75; sc->cb[5] = 0.73; sc->mat[5] = 0;

    /* 6: Ceiling area light (emissive sphere recessed entering ceiling) */
    sc->cx[6] = 0.0; sc->cy[6] = 10.05; sc->cz[6] = -4.6; sc->rad[6] = 8.0;
    sc->er[6] = 14.0; sc->eg[6] = 13.0; sc->eb[6] = 11.5;
    sc->cr[6] = 0.0; sc->cg[6] = 0.0; sc->cb[6] = 0.0; sc->mat[6] = 0;

    /* 7: Matte diffuse sphere (back-center-left) */
    sc->cx[7] = -0.15; sc->cy[7] = -1.25; sc->cz[7] = -5.6; sc->rad[7] = 0.75;
    sc->er[7] = 0.0; sc->eg[7] = 0.0; sc->eb[7] = 0.0;
    sc->cr[7] = 0.85; sc->cg[7] = 0.72; sc->cb[7] = 0.30; sc->mat[7] = 0;

    /* 8: Mirror-metallic sphere (left-front) */
    sc->cx[8] = -1.30; sc->cy[8] = -1.15; sc->cz[8] = -4.5; sc->rad[8] = 0.85;
    sc->er[8] = 0.0; sc->eg[8] = 0.0; sc->eb[8] = 0.0;
    sc->cr[8] = 0.94; sc->cg[8] = 0.94; sc->cb[8] = 0.96; sc->mat[8] = 1;

    /* 9: Dielectric glass sphere (right-front) */
    sc->cx[9] = 1.15; sc->cy[9] = -1.20; sc->cz[9] = -4.0; sc->rad[9] = 0.80;
    sc->er[9] = 0.0; sc->eg[9] = 0.0; sc->eb[9] = 0.0;
    sc->cr[9] = 0.96; sc->cg[9] = 0.98; sc->cb[9] = 0.99; sc->mat[9] = 2;
}

static int intersect_scene(const Scene *sc, Vec3 ro, Vec3 rd, double *out_t) {
    int best_id = -1;
    double best_t = INF_DIST;
    for (int i = 0; i < NUM_SPHERES; i++) {
        double ocx = sc->cx[i] - ro.x;
        double ocy = sc->cy[i] - ro.y;
        double ocz = sc->cz[i] - ro.z;
        double b = ocx * rd.x + ocy * rd.y + ocz * rd.z;
        double det = b * b - (ocx * ocx + ocy * ocy + ocz * ocz) + sc->rad[i] * sc->rad[i];
        if (det >= 0.0) {
            double sq = sqrt(det);
            double t1 = b - sq;
            double t2 = b + sq;
            double th = (t1 > 1.0e-4) ? t1 : ((t2 > 1.0e-4) ? t2 : -1.0);
            if (th > 0.0 && th < best_t) {
                best_t = th;
                best_id = i;
            }
        }
    }
    *out_t = best_t;
    return best_id;
}

static Vec3 sample_diffuse(Vec3 nl, double u1, double u2) {
    double r1 = 2.0 * PI_VAL * u1;
    double r2s = sqrt(u2);
    Vec3 tmp = (fabs(nl.x) > 0.1) ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 u_ax = v3_norm(v3_cross(tmp, nl));
    Vec3 v_ax = v3_cross(nl, u_ax);
    double c = cos(r1) * r2s;
    double s = sin(r1) * r2s;
    double z = sqrt(1.0 - u2);
    return v3_norm(v3(
        u_ax.x * c + v_ax.x * s + nl.x * z,
        u_ax.y * c + v_ax.y * s + nl.y * z,
        u_ax.z * c + v_ax.z * s + nl.z * z
    ));
}

static Vec3 trace_path(const Scene *sc, Vec3 init_ro, Vec3 init_rd,
                       int64_t *rng_io, int64_t *rays_io) {
    Vec3 ro = init_ro;
    Vec3 rd = init_rd;
    Vec3 rad = v3(0.0, 0.0, 0.0);
    Vec3 tp = v3(1.0, 1.0, 1.0);
    int64_t rng = *rng_io;
    int64_t rays = 0;

    for (int bounce = 0; bounce < MAX_BOUNCES; bounce++) {
        rays++;
        double hit_t = INF_DIST;
        int hit_id = intersect_scene(sc, ro, rd, &hit_t);
        if (hit_id < 0) {
            break;
        }

        Vec3 em = v3(sc->er[hit_id], sc->eg[hit_id], sc->eb[hit_id]);
        rad = v3_add(rad, v3_mul(tp, em));

        Vec3 alb = v3(sc->cr[hit_id], sc->cg[hit_id], sc->cb[hit_id]);
        double p_max = max3(alb.x, alb.y, alb.z);
        if (p_max <= 1.0e-6) {
            break;
        }

        if (bounce >= 2) {
            double p_surv = (p_max < 0.1) ? 0.1 : ((p_max > 0.95) ? 0.95 : p_max);
            rng = xorshift56_next(rng);
            if (xorshift56_unit(rng) >= p_surv) {
                break;
            }
            alb = v3_scale(alb, 1.0 / p_surv);
        }

        Vec3 p = v3_add(ro, v3_scale(rd, hit_t));
        Vec3 n = v3_norm(v3(p.x - sc->cx[hit_id], p.y - sc->cy[hit_id], p.z - sc->cz[hit_id]));
        Vec3 nl = (v3_dot(n, rd) < 0.0) ? n : v3_scale(n, -1.0);
        int mat = sc->mat[hit_id];

        tp = v3_mul(tp, alb);

        if (mat == 0) {
            rng = xorshift56_next(rng);
            double u1 = xorshift56_unit(rng);
            rng = xorshift56_next(rng);
            double u2 = xorshift56_unit(rng);
            rd = sample_diffuse(nl, u1, u2);
            ro = v3_add(p, v3_scale(nl, 1.0e-4));
        } else if (mat == 1) {
            rd = v3_norm(v3_sub(rd, v3_scale(n, 2.0 * v3_dot(n, rd))));
            ro = v3_add(p, v3_scale(nl, 1.0e-4));
        } else {
            Vec3 refl_d = v3_norm(v3_sub(rd, v3_scale(n, 2.0 * v3_dot(n, rd))));
            int entering = (v3_dot(n, nl) > 0.0);
            double nc = 1.0;
            double nt = 1.5;
            double nnt = entering ? (nc / nt) : (nt / nc);
            double ddn = v3_dot(rd, nl);
            double cos2t = 1.0 - nnt * nnt * (1.0 - ddn * ddn);
            if (cos2t < 0.0) {
                rd = refl_d;
                ro = v3_add(p, v3_scale(nl, 1.0e-4));
            } else {
                double sign = entering ? 1.0 : -1.0;
                Vec3 tdir = v3_norm(v3_sub(v3_scale(rd, nnt),
                                           v3_scale(n, sign * (ddn * nnt + sqrt(cos2t)))));
                double r0 = 0.04;
                double c = 1.0 - (entering ? (0.0 - ddn) : v3_dot(tdir, n));
                double re = r0 + (1.0 - r0) * c * c * c * c * c;
                rng = xorshift56_next(rng);
                if (xorshift56_unit(rng) < re) {
                    rd = refl_d;
                    ro = v3_add(p, v3_scale(nl, 1.0e-4));
                } else {
                    rd = tdir;
                    ro = v3_sub(p, v3_scale(nl, 1.0e-4));
                }
            }
        }
    }

    *rng_io = rng;
    *rays_io += rays;
    return rad;
}

static inline int64_t to_u8(double v) {
    int64_t q = (int64_t)floor(sqrt(clamp01(v)) * 255.0 + 0.5);
    if (q < 0) return 0;
    if (q > 255) return 255;
    return q;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }

    int width = 48;
    int height = 36;
    int spp = 8 * scale;

    Scene sc;
    init_scene(&sc);

    Vec3 cam_o = v3(0.0, 0.05, 1.2);
    double aspect = (double)width / (double)height;
    double inv_w = 1.0 / (double)width;
    double inv_h = 1.0 / (double)height;
    double inv_spp = 1.0 / (double)spp;

    int64_t checksum = 0;
    int64_t total_rays = 0;

    for (int py = 0; py < height; py++) {
        for (int px = 0; px < width; px++) {
            int64_t pix_idx = (int64_t)py * (int64_t)width + (int64_t)px;
            int64_t rng = splitmix56(pix_idx * 1000003LL + 424242LL);
            double ar = 0.0, ag = 0.0, ab = 0.0;
            for (int s = 0; s < spp; s++) {
                rng = xorshift56_next(rng);
                double jx = xorshift56_unit(rng);
                rng = xorshift56_next(rng);
                double jy = xorshift56_unit(rng);

                double u = (2.0 * (((double)px + jx) * inv_w) - 1.0) * aspect;
                double v = 1.0 - 2.0 * (((double)py + jy) * inv_h);
                Vec3 rd = v3_norm(v3(u, v - 0.08, -1.55));
                Vec3 c = trace_path(&sc, cam_o, rd, &rng, &total_rays);
                ar += c.x;
                ag += c.y;
                ab += c.z;
            }
            int64_t r8 = to_u8(ar * inv_spp);
            int64_t g8 = to_u8(ag * inv_spp);
            int64_t b8 = to_u8(ab * inv_spp);
            int64_t packed = r8 * 65536LL + g8 * 256LL + b8;
            checksum = (checksum * 131LL + packed) % 2147483647LL;
        }
    }

    printf("pathtracer scale=%d width=%d height=%d spp=%d rays=%lld checksum=%lld\n",
           scale, width, height, spp, (long long)total_rays, (long long)checksum);
    return 0;
}
