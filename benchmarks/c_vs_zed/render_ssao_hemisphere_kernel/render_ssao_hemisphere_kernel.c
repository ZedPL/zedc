/*
 * Screen-Space Ambient Occlusion (SSAO) Hemisphere Kernel + Separable Bilateral Blur (C99).
 *
 * Deterministic workload (fixed split-32 Xorshift64 seeds, zero external inputs, scale=1..8):
 *   - 128x128 synthetic view-space depth and normal buffer (16,384 pixels) ray-cast against
 *     an analytic architectural gallery (ground plane, 3 walls, 8 animated spheres, 3 boxes).
 *   - 16-sample tangent-space cosine/accelerating hemisphere kernel with 4x4 tiled rotation
 *     noise, Gram-Schmidt TBN orthonormalization, depth-buffer projection, and quadratic
 *     range-check falloff.
 *   - Separable 9-tap (radius=4) horizontal + vertical depth- and normal-aware bilateral blur.
 *   - Strict IEEE-754 binary64 arithmetic throughout, reporting exact bit-cast uint64 checksums.
 *
 * Bit-exact parity with Pure Zed (`render_ssao_hemisphere_kernel.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define IMG_W 128
#define IMG_H 128
#define PIXELS (IMG_W * IMG_H)
#define KERNEL_N 16
#define NOISE_N 16
#define BLUR_R 4
#define BASE_FRAMES 24
#define NUM_SPHERES 8
#define NUM_BOXES 3

#define CAM_FX 110.0
#define CAM_FY 110.0
#define CAM_CX 64.0
#define CAM_CY 64.0
#define Z_NEAR 0.5
#define Z_FAR 32.0
#define INF_D 1.0e30

#define SSAO_RADIUS 0.85
#define SSAO_BIAS 0.035
#define BILAT_SIGMA_Z 0.45

#define FNV_HI 0xcbf29ce4u
#define FNV_LO 0x84222325u

static const double SPAT_W[BLUR_R + 1] = {
    1.0,
    0.8824969025845955,
    0.6065306597126334,
    0.32465246735834974,
    0.1353352832366127
};

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    uint32_t hi, lo;
} U64;

typedef struct {
    double cx, cy, cz, r;
} Sphere;

typedef struct {
    double min_x, min_y, min_z;
    double max_x, max_y, max_z;
} Box;

typedef struct {
    int hit;
    double t;
    Vec3 nrm;
} Hit;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double fclamp(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline double fabs_d(double x) { return x < 0.0 ? -x : x; }
static inline int clamp_i(int v, int lo, int hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vscale(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    );
}

static inline Vec3 vnorm(Vec3 a) {
    double l2 = vdot(a, a);
    if (l2 <= 1.0e-24) return v3(0.0, 0.0, 1.0);
    return vscale(a, 1.0 / sqrt(l2));
}

static inline double safe_inv(double d) {
    if (fabs_d(d) < 1.0e-12) return d < 0.0 ? -1.0e12 : 1.0e12;
    return 1.0 / d;
}

static inline U64 xorshift64_step(U64 s) {
    uint32_t sh_hi1 = ((s.hi & 0x7ffffu) << 13) | (s.lo >> 19);
    uint32_t sh_lo1 = (s.lo & 0x7ffffu) << 13;
    uint32_t hi1 = s.hi ^ sh_hi1;
    uint32_t lo1 = s.lo ^ sh_lo1;

    uint32_t sh_hi2 = hi1 >> 7;
    uint32_t sh_lo2 = (lo1 >> 7) | ((hi1 & 0x7fu) << 25);
    uint32_t hi2 = hi1 ^ sh_hi2;
    uint32_t lo2 = lo1 ^ sh_lo2;

    uint32_t sh_hi3 = ((hi2 & 0x7fffu) << 17) | (lo2 >> 15);
    uint32_t sh_lo3 = (lo2 & 0x7fffu) << 17;
    U64 out = {hi2 ^ sh_hi3, lo2 ^ sh_lo3};
    return out;
}

static inline double rng_to_f64(U64 s) {
    return ((double)s.hi * 2097152.0 + (double)(s.lo >> 11)) * 1.1102230246251565e-16;
}

static inline U64 f64_to_u64_bits(double x) {
    uint64_t bits = 0ULL;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    U64 out = {(uint32_t)(bits >> 32), (uint32_t)(bits & 0xffffffffULL)};
    return out;
}

static inline U64 fnv64_step(U64 h, U64 v) {
    uint64_t x_hi = (uint64_t)(h.hi ^ v.hi);
    uint64_t x_lo = (uint64_t)(h.lo ^ v.lo);
    uint64_t lo_p = x_lo * 435ULL;
    uint32_t new_lo = (uint32_t)(lo_p & 0xffffffffULL);
    uint64_t carry = lo_p >> 32;
    uint32_t new_hi = (uint32_t)((x_hi * 435ULL + x_lo * 256ULL + carry) & 0xffffffffULL);
    U64 out = {new_hi, new_lo};
    return out;
}

static void init_kernel(double kx[KERNEL_N], double ky[KERNEL_N], double kz[KERNEL_N]) {
    U64 rng = {0x9e3779b9u, 0x85ebca6bu};
    for (int i = 0; i < KERNEL_N; i++) {
        rng = xorshift64_step(rng);
        double sx = rng_to_f64(rng) * 2.0 - 1.0;
        rng = xorshift64_step(rng);
        double sy = rng_to_f64(rng) * 2.0 - 1.0;
        rng = xorshift64_step(rng);
        double sz = 0.1 + rng_to_f64(rng) * 0.9;
        Vec3 dir = vnorm(v3(sx, sy, sz));
        double t = (double)(i + 1) / (double)KERNEL_N;
        double scale = 0.1 + 0.9 * (t * t);
        kx[i] = dir.x * scale;
        ky[i] = dir.y * scale;
        kz[i] = dir.z * scale;
    }
}

static void init_noise(double nx[NOISE_N], double ny[NOISE_N]) {
    U64 rng = {0x7f4a7c15u, 0xc2b2ae3du};
    for (int i = 0; i < NOISE_N; i++) {
        rng = xorshift64_step(rng);
        double rx = rng_to_f64(rng) * 2.0 - 1.0;
        rng = xorshift64_step(rng);
        double ry = rng_to_f64(rng) * 2.0 - 1.0;
        double l2 = rx * rx + ry * ry;
        if (l2 <= 1.0e-24) {
            nx[i] = 1.0;
            ny[i] = 0.0;
        } else {
            double inv = 1.0 / sqrt(l2);
            nx[i] = rx * inv;
            ny[i] = ry * inv;
        }
    }
}

static double wave_offset(int frame, int idx) {
    int m = (frame * 5 + idx * 7) % 32;
    double u = (double)m / 16.0 - 1.0;
    return 1.0 - 2.0 * u * u;
}

static void build_scene(int frame, Sphere spheres[NUM_SPHERES], Box boxes[NUM_BOXES]) {
    const double base_sp[NUM_SPHERES][4] = {
        {-2.6, -1.10, -6.2, 1.05},
        {-0.4, -1.25, -5.4, 0.92},
        { 1.8, -1.00, -6.0, 1.12},
        { 3.6, -1.20, -7.2, 0.95},
        {-3.4, -0.60, -9.6, 1.30},
        {-0.8, -0.80, -9.0, 1.15},
        { 2.1, -0.70, -9.8, 1.22},
        { 0.3,  1.25, -11.4, 1.35}
    };
    for (int i = 0; i < NUM_SPHERES; i++) {
        double w = wave_offset(frame, i);
        spheres[i].cx = base_sp[i][0] + 0.125 * w;
        spheres[i].cy = base_sp[i][1] + 0.1875 * w;
        spheres[i].cz = base_sp[i][2];
        spheres[i].r = base_sp[i][3];
    }

    double bshift0 = 0.0625 * wave_offset(frame, 11);
    double bshift1 = 0.0625 * wave_offset(frame, 12);
    double bshift2 = 0.03125 * wave_offset(frame, 13);
    boxes[0].min_x = -4.9;
    boxes[0].min_y = -2.20;
    boxes[0].min_z = -11.2;
    boxes[0].max_x = -3.6;
    boxes[0].max_y = 0.50 + bshift0;
    boxes[0].max_z = -9.6;

    boxes[1].min_x = 3.5;
    boxes[1].min_y = -2.20;
    boxes[1].min_z = -11.4;
    boxes[1].max_x = 4.9;
    boxes[1].max_y = 0.45 + bshift1;
    boxes[1].max_z = -9.8;

    boxes[2].min_x = -1.6;
    boxes[2].min_y = -2.20;
    boxes[2].min_z = -12.6;
    boxes[2].max_x = 1.6;
    boxes[2].max_y = -0.75 + bshift2;
    boxes[2].max_z = -11.0;
}

static Hit trace_scene(Vec3 rd, const Sphere spheres[NUM_SPHERES], const Box boxes[NUM_BOXES]) {
    Hit best;
    best.hit = 0;
    best.t = INF_D;
    best.nrm = v3(0.0, 0.0, 1.0);

    /* Floor plane y = -2.2 */
    if (rd.y < -1.0e-9) {
        double tf = -2.2 / rd.y;
        if (tf > Z_NEAR && tf < best.t) {
            double hx = rd.x * tf;
            double hz = rd.z * tf;
            if (hx >= -6.5 && hx <= 6.5 && hz >= -14.5 && hz <= -1.0) {
                best.hit = 1;
                best.t = tf;
                best.nrm = v3(0.0, 1.0, 0.0);
            }
        }
    }

    /* Back wall z = -14.5 */
    if (rd.z < -1.0e-9) {
        double tw = -14.5 / rd.z;
        if (tw > Z_NEAR && tw < best.t) {
            double hx = rd.x * tw;
            double hy = rd.y * tw;
            if (hx >= -6.5 && hx <= 6.5 && hy >= -2.2 && hy <= 5.5) {
                best.hit = 1;
                best.t = tw;
                best.nrm = v3(0.0, 0.0, 1.0);
            }
        }
    }

    /* Left wall x = -6.5 */
    if (rd.x < -1.0e-9) {
        double tl = -6.5 / rd.x;
        if (tl > Z_NEAR && tl < best.t) {
            double hy = rd.y * tl;
            double hz = rd.z * tl;
            if (hy >= -2.2 && hy <= 5.5 && hz >= -14.5 && hz <= -1.0) {
                best.hit = 1;
                best.t = tl;
                best.nrm = v3(1.0, 0.0, 0.0);
            }
        }
    }

    /* Right wall x = 6.5 */
    if (rd.x > 1.0e-9) {
        double tr = 6.5 / rd.x;
        if (tr > Z_NEAR && tr < best.t) {
            double hy = rd.y * tr;
            double hz = rd.z * tr;
            if (hy >= -2.2 && hy <= 5.5 && hz >= -14.5 && hz <= -1.0) {
                best.hit = 1;
                best.t = tr;
                best.nrm = v3(-1.0, 0.0, 0.0);
            }
        }
    }

    /* Spheres */
    for (int i = 0; i < NUM_SPHERES; i++) {
        Vec3 oc = v3(-spheres[i].cx, -spheres[i].cy, -spheres[i].cz);
        double b = vdot(oc, rd);
        double c = vdot(oc, oc) - spheres[i].r * spheres[i].r;
        double disc = b * b - c;
        if (disc > 0.0) {
            double sq = sqrt(disc);
            double t = -b - sq;
            if (t <= Z_NEAR) t = -b + sq;
            if (t > Z_NEAR && t < best.t) {
                Vec3 hp = vscale(rd, t);
                Vec3 nrm = vnorm(v3(hp.x - spheres[i].cx, hp.y - spheres[i].cy, hp.z - spheres[i].cz));
                best.hit = 1;
                best.t = t;
                best.nrm = nrm;
            }
        }
    }

    /* Axis-aligned boxes */
    double inv_x = safe_inv(rd.x);
    double inv_y = safe_inv(rd.y);
    double inv_z = safe_inv(rd.z);
    for (int i = 0; i < NUM_BOXES; i++) {
        double tx0 = boxes[i].min_x * inv_x;
        double tx1 = boxes[i].max_x * inv_x;
        double txmin = fmin2(tx0, tx1);
        double txmax = fmax2(tx0, tx1);

        double ty0 = boxes[i].min_y * inv_y;
        double ty1 = boxes[i].max_y * inv_y;
        double tymin = fmin2(ty0, ty1);
        double tymax = fmax2(ty0, ty1);

        double tz0 = boxes[i].min_z * inv_z;
        double tz1 = boxes[i].max_z * inv_z;
        double tzmin = fmin2(tz0, tz1);
        double tzmax = fmax2(tz0, tz1);

        double tmin = fmax2(fmax2(txmin, tymin), tzmin);
        double tmax = fmin2(fmin2(txmax, tymax), tzmax);
        if (tmax >= fmax2(tmin, Z_NEAR) && tmin > Z_NEAR && tmin < best.t) {
            Vec3 nrm;
            if (tmin == txmin) {
                nrm = v3(rd.x > 0.0 ? -1.0 : 1.0, 0.0, 0.0);
            } else if (tmin == tymin) {
                nrm = v3(0.0, rd.y > 0.0 ? -1.0 : 1.0, 0.0);
            } else {
                nrm = v3(0.0, 0.0, rd.z > 0.0 ? -1.0 : 1.0);
            }
            best.hit = 1;
            best.t = tmin;
            best.nrm = nrm;
        }
    }

    return best;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    if (s[0] == '\0') return 1;
    long long acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return 1;
        acc = acc * 10 + (s[i] - '0');
        if (acc > 8) return 8;
    }
    return acc >= 1 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int frames = BASE_FRAMES * scale;

    double kx[KERNEL_N], ky[KERNEL_N], kz[KERNEL_N];
    double rnx[NOISE_N], rny[NOISE_N];
    init_kernel(kx, ky, kz);
    init_noise(rnx, rny);

    double *pos_x = (double *)calloc(PIXELS, sizeof(double));
    double *pos_y = (double *)calloc(PIXELS, sizeof(double));
    double *pos_z = (double *)calloc(PIXELS, sizeof(double));
    double *nrm_x = (double *)calloc(PIXELS, sizeof(double));
    double *nrm_y = (double *)calloc(PIXELS, sizeof(double));
    double *nrm_z = (double *)calloc(PIXELS, sizeof(double));
    double *depth = (double *)calloc(PIXELS, sizeof(double));
    int *hit_buf = (int *)calloc(PIXELS, sizeof(int));
    double *ao_raw = (double *)calloc(PIXELS, sizeof(double));
    double *ao_tmp = (double *)calloc(PIXELS, sizeof(double));
    double *ao_blur = (double *)calloc(PIXELS, sizeof(double));
    double *ao_accum = (double *)calloc(PIXELS, sizeof(double));

    if (!pos_x || !pos_y || !pos_z || !nrm_x || !nrm_y || !nrm_z ||
        !depth || !hit_buf || !ao_raw || !ao_tmp || !ao_blur || !ao_accum) {
        return 1;
    }

    int64_t total_hits = 0;
    int64_t total_occluded = 0;
    int64_t total_blur_taps = 0;

    Sphere spheres[NUM_SPHERES];
    Box boxes[NUM_BOXES];

    for (int f = 0; f < frames; f++) {
        build_scene(f, spheres, boxes);

        /* Pass 0: Synthesize 128x128 view-space depth and normal buffer */
        for (int y = 0; y < IMG_H; y++) {
            double py_ndc = (CAM_CY - ((double)y + 0.5)) / CAM_FY;
            for (int x = 0; x < IMG_W; x++) {
                int idx = y * IMG_W + x;
                double px_ndc = (((double)x + 0.5) - CAM_CX) / CAM_FX;
                Vec3 rd = vnorm(v3(px_ndc, py_ndc, -1.0));
                Hit h = trace_scene(rd, spheres, boxes);
                if (h.hit) {
                    Vec3 hp = vscale(rd, h.t);
                    pos_x[idx] = hp.x;
                    pos_y[idx] = hp.y;
                    pos_z[idx] = hp.z;
                    nrm_x[idx] = h.nrm.x;
                    nrm_y[idx] = h.nrm.y;
                    nrm_z[idx] = h.nrm.z;
                    depth[idx] = -hp.z;
                    hit_buf[idx] = 1;
                    total_hits++;
                } else {
                    pos_x[idx] = 0.0;
                    pos_y[idx] = 0.0;
                    pos_z[idx] = -Z_FAR;
                    nrm_x[idx] = 0.0;
                    nrm_y[idx] = 0.0;
                    nrm_z[idx] = 1.0;
                    depth[idx] = Z_FAR;
                    hit_buf[idx] = 0;
                }
            }
        }

        /* Pass 1: 16-sample tangent-space hemisphere SSAO */
        for (int y = 0; y < IMG_H; y++) {
            int ny_i = (y & 3) * 4;
            for (int x = 0; x < IMG_W; x++) {
                int idx = y * IMG_W + x;
                if (hit_buf[idx] == 0) {
                    ao_raw[idx] = 1.0;
                } else {
                    Vec3 p = v3(pos_x[idx], pos_y[idx], pos_z[idx]);
                    Vec3 n = v3(nrm_x[idx], nrm_y[idx], nrm_z[idx]);
                    int nidx = ny_i + (x & 3);
                    Vec3 rv = v3(rnx[nidx], rny[nidx], 0.0);
                    double rn = vdot(rv, n);
                    Vec3 t_raw = vsub(rv, vscale(n, rn));
                    double tl2 = vdot(t_raw, t_raw);
                    Vec3 tang;
                    if (tl2 <= 1.0e-18) {
                        Vec3 alt = fabs_d(n.x) < 0.9 ? v3(1.0, 0.0, 0.0) : v3(0.0, 1.0, 0.0);
                        tang = vnorm(vcross(n, alt));
                    } else {
                        tang = vscale(t_raw, 1.0 / sqrt(tl2));
                    }
                    Vec3 bitang = vcross(n, tang);

                    double occ = 0.0;
                    for (int k = 0; k < KERNEL_N; k++) {
                        double sx = p.x + (tang.x * kx[k] + bitang.x * ky[k] + n.x * kz[k]) * SSAO_RADIUS;
                        double sy = p.y + (tang.y * kx[k] + bitang.y * ky[k] + n.y * kz[k]) * SSAO_RADIUS;
                        double sz = p.z + (tang.z * kx[k] + bitang.z * ky[k] + n.z * kz[k]) * SSAO_RADIUS;
                        double frag_depth = -sz;
                        if (frag_depth > Z_NEAR) {
                            double inv_d = 1.0 / frag_depth;
                            int ux = clamp_i((int)(CAM_CX + CAM_FX * sx * inv_d), 0, IMG_W - 1);
                            int uy = clamp_i((int)(CAM_CY - CAM_FY * sy * inv_d), 0, IMG_H - 1);
                            double s_depth = depth[uy * IMG_W + ux];
                            double delta = fabs_d(frag_depth - s_depth);
                            if (delta < SSAO_RADIUS && s_depth <= frag_depth - SSAO_BIAS) {
                                double q = delta / SSAO_RADIUS;
                                occ += 1.0 - q * q;
                                total_occluded++;
                            }
                        }
                    }
                    ao_raw[idx] = fclamp(1.0 - occ / (double)KERNEL_N, 0.0, 1.0);
                }
            }
        }

        /* Pass 2: Separable bilateral blur - Horizontal 9-tap */
        for (int y = 0; y < IMG_H; y++) {
            int row = y * IMG_W;
            for (int x = 0; x < IMG_W; x++) {
                int idx = row + x;
                if (hit_buf[idx] == 0) {
                    ao_tmp[idx] = 1.0;
                } else {
                    double dc = depth[idx];
                    double ncx = nrm_x[idx];
                    double ncy = nrm_y[idx];
                    double ncz = nrm_z[idx];
                    double sum_v = 0.0;
                    double sum_w = 0.0;
                    for (int d = -BLUR_R; d <= BLUR_R; d++) {
                        int nx_c = clamp_i(x + d, 0, IMG_W - 1);
                        int nidx = row + nx_c;
                        int ad = d < 0 ? -d : d;
                        double dz = (depth[nidx] - dc) / BILAT_SIGMA_Z;
                        double wz = 1.0 / (1.0 + dz * dz);
                        double nd = fmax2(0.0, ncx * nrm_x[nidx] + ncy * nrm_y[nidx] + ncz * nrm_z[nidx]);
                        double nd2 = nd * nd;
                        double wn = nd2 * nd2;
                        double w = SPAT_W[ad] * wz * wn;
                        sum_v += ao_raw[nidx] * w;
                        sum_w += w;
                        total_blur_taps++;
                    }
                    ao_tmp[idx] = sum_w > 1.0e-18 ? (sum_v / sum_w) : ao_raw[idx];
                }
            }
        }

        /* Pass 3: Separable bilateral blur - Vertical 9-tap */
        for (int y = 0; y < IMG_H; y++) {
            int row = y * IMG_W;
            for (int x = 0; x < IMG_W; x++) {
                int idx = row + x;
                if (hit_buf[idx] == 0) {
                    ao_blur[idx] = 1.0;
                } else {
                    double dc = depth[idx];
                    double ncx = nrm_x[idx];
                    double ncy = nrm_y[idx];
                    double ncz = nrm_z[idx];
                    double sum_v = 0.0;
                    double sum_w = 0.0;
                    for (int d = -BLUR_R; d <= BLUR_R; d++) {
                        int ny_c = clamp_i(y + d, 0, IMG_H - 1);
                        int nidx = ny_c * IMG_W + x;
                        int ad = d < 0 ? -d : d;
                        double dz = (depth[nidx] - dc) / BILAT_SIGMA_Z;
                        double wz = 1.0 / (1.0 + dz * dz);
                        double nd = fmax2(0.0, ncx * nrm_x[nidx] + ncy * nrm_y[nidx] + ncz * nrm_z[nidx]);
                        double nd2 = nd * nd;
                        double wn = nd2 * nd2;
                        double w = SPAT_W[ad] * wz * wn;
                        sum_v += ao_tmp[nidx] * w;
                        sum_w += w;
                        total_blur_taps++;
                    }
                    ao_blur[idx] = sum_w > 1.0e-18 ? (sum_v / sum_w) : ao_tmp[idx];
                }
                ao_accum[idx] += ao_blur[idx];
            }
        }
    }

    /* Final IEEE-754 f64 bit-cast uint64 checksums */
    double inv_frames = 1.0 / (double)frames;
    U64 h_blur = {FNV_HI, FNV_LO};
    U64 h_raw = {FNV_HI, FNV_LO};
    double ao_sum = 0.0;
    for (int i = 0; i < PIXELS; i++) {
        double v_avg = ao_accum[i] * inv_frames;
        ao_sum += v_avg;
        h_blur = fnv64_step(h_blur, f64_to_u64_bits(v_avg));
        h_raw = fnv64_step(h_raw, f64_to_u64_bits(ao_raw[i]));
    }
    double mean_ao = ao_sum / (double)PIXELS;
    U64 mean_bits = f64_to_u64_bits(mean_ao);

    printf(
        "render_ssao_hemisphere_kernel scale=%d width=%d height=%d samples=%d blur_r=%d frames=%d "
        "hits=%lld occluded=%lld blur_taps=%lld mean_ao_u64=0x%08x%08x raw_ao_u64=0x%08x%08x "
        "checksum_u64=0x%08x%08x\n",
        scale,
        IMG_W,
        IMG_H,
        KERNEL_N,
        BLUR_R,
        frames,
        (long long)total_hits,
        (long long)total_occluded,
        (long long)total_blur_taps,
        mean_bits.hi,
        mean_bits.lo,
        h_raw.hi,
        h_raw.lo,
        h_blur.hi,
        h_blur.lo
    );

    free(pos_x);
    free(pos_y);
    free(pos_z);
    free(nrm_x);
    free(nrm_y);
    free(nrm_z);
    free(depth);
    free(hit_buf);
    free(ao_raw);
    free(ao_tmp);
    free(ao_blur);
    free(ao_accum);
    return 0;
}
