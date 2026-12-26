/*
 * Screen-Space Ambient Occlusion (SSAO) Hemisphere Sampling + 5x5
 * Edge-Preserving Bilateral Blur Benchmark (Strict C99).
 *
 * Deterministic workload (fixed Xorshift64 seeds, zero external inputs):
 *   - 128x128 synthetic view-space depth and normal G-buffer (16,384 pixels)
 *     ray-cast per frame against an analytic architectural room (floor,
 *     ceiling, 3 walls, 6 orbiting spheres, 2 axis-aligned pillars).
 *   - Pass 1: 16-sample tangent-space hemisphere SSAO with 4x4 tiled
 *     rotation noise, Gram-Schmidt TBN basis, pinhole projection, and
 *     distance range-check falloff.
 *   - Pass 2: Full 5x5 (25-tap) 2D edge-preserving bilateral blur combining
 *     spatial Gaussian weights, depth Gaussian falloff, and normal cos^4
 *     similarity weights.
 *   - Strict IEEE-754 non-contracting binary64 arithmetic (-ffp-contract=off)
 *     with exact bit-cast uint64 FNV-1a checksums.
 *
 * Bit-exact parity with Pure Zed (`render_ssao_bilateral_blur.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    IMG_W = 128,
    IMG_H = 128,
    PIXELS = IMG_W * IMG_H,
    KERNEL_N = 16,
    NOISE_N = 16,
    BLUR_R = 2,
    N_FRAMES = 8,
    NUM_SPHERES = 6,
    NUM_BOXES = 2
};

static const double CAM_FX = 104.0;
static const double CAM_FY = 104.0;
static const double CAM_CX = 64.0;
static const double CAM_CY = 64.0;
static const double INF_D = 1.0e30;
static const double SSAO_RADIUS = 0.80;
static const double SSAO_BIAS = 0.030;
static const double INV_2_SIGMA_Z2 = 1.0 / (2.0 * 0.35 * 0.35);

static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;

/* Spatial Gaussian weights exp(-d2 / (2 * 1.5^2)) for d2 = dx*dx + dy*dy in 0..8 */
static const double SPAT_W[9] = {
    1.0,
    0.8007374029168081,
    0.6411803884299546,
    0.5134171190325920,
    0.41111229050718745,
    0.3291929878079056,
    0.26359713811572677,
    0.21107208779207407,
    0.1690133154060661
};

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double cx;
    double cy;
    double cz;
    double r;
} Sphere;

typedef struct {
    double min_x;
    double min_y;
    double min_z;
    double max_x;
    double max_y;
    double max_z;
} Box;

typedef struct {
    double t;
    Vec3 nrm;
} Hit;

typedef struct {
    double kx[KERNEL_N];
    double ky[KERNEL_N];
    double kz[KERNEL_N];
} KernelTbl;

typedef struct {
    double nx[NOISE_N];
    double ny[NOISE_N];
} NoiseTbl;

typedef struct {
    double *pos_x;
    double *pos_y;
    double *pos_z;
    double *nrm_x;
    double *nrm_y;
    double *nrm_z;
    double *depth;
    double *ao_raw;
    double *ao_blur;
} SsaoBuffers;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static double fclamp(double x, double lo, double hi) {
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

static int clamp_i(int v, int lo, int hi) {
    if (v < lo) {
        return lo;
    }
    if (v > hi) {
        return hi;
    }
    return v;
}

static Vec3 v3(double x, double y, double z) {
    Vec3 v;
    v.x = x;
    v.y = y;
    v.z = z;
    return v;
}

static Vec3 vscale(Vec3 a, double s) {
    return v3(a.x * s, a.y * s, a.z * s);
}

static double vdot(Vec3 a, Vec3 b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

static Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    );
}

static Vec3 vnorm(Vec3 a) {
    double l2 = vdot(a, a);
    if (l2 <= 1.0e-24) {
        return v3(0.0, 0.0, 1.0);
    }
    return vscale(a, 1.0 / sqrt(l2));
}

static double safe_inv(double d) {
    if (fabs_d(d) < 1.0e-12) {
        return d < 0.0 ? -1.0e12 : 1.0e12;
    }
    return 1.0 / d;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
               - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0
                       + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0
                       + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0
               + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc = acc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static uint64_t xorshift64_step(uint64_t x) {
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}

static double rng_to_f64(uint64_t x) {
    double hi = (double)(uint32_t)(x >> 32);
    double lo = (double)(uint32_t)((x & 0xffffffffULL) >> 11);
    return (hi * 2097152.0 + lo) * 1.1102230246251565e-16;
}

static uint64_t f64_to_u64_bits(double x) {
    if (x == 0.0) {
        return 0ULL;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static uint64_t fnv64_mix_u64(uint64_t h, uint64_t w) {
    return (h ^ w) * FNV64_PRIME;
}

static uint64_t fnv64_f64_slice(uint64_t h, const double *arr, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_mix_u64(h, f64_to_u64_bits(arr[i]));
    }
    return h;
}

static void init_kernel(KernelTbl *kt) {
    uint64_t rng = (2654435769ULL << 32) | 2246822507ULL;
    for (int i = 0; i < KERNEL_N; i++) {
        rng = xorshift64_step(rng);
        double sx = rng_to_f64(rng) * 2.0 - 1.0;
        rng = xorshift64_step(rng);
        double sy = rng_to_f64(rng) * 2.0 - 1.0;
        rng = xorshift64_step(rng);
        double sz = 0.12 + rng_to_f64(rng) * 0.88;
        Vec3 dir = vnorm(v3(sx, sy, sz));
        double t = (double)(i + 1) / (double)KERNEL_N;
        double sc = 0.1 + 0.9 * (t * t);
        kt->kx[i] = dir.x * sc;
        kt->ky[i] = dir.y * sc;
        kt->kz[i] = dir.z * sc;
    }
}

static void init_noise(NoiseTbl *nt) {
    uint64_t rng = (3266489917ULL << 32) | 668265263ULL;
    for (int i = 0; i < NOISE_N; i++) {
        rng = xorshift64_step(rng);
        double rx = rng_to_f64(rng) * 2.0 - 1.0;
        rng = xorshift64_step(rng);
        double ry = rng_to_f64(rng) * 2.0 - 1.0;
        double l2 = rx * rx + ry * ry;
        if (l2 <= 1.0e-18) {
            nt->nx[i] = 1.0;
            nt->ny[i] = 0.0;
        } else {
            double inv_l = 1.0 / sqrt(l2);
            nt->nx[i] = rx * inv_l;
            nt->ny[i] = ry * inv_l;
        }
    }
}

static void build_scene(int frame, Sphere spheres[NUM_SPHERES], Box boxes[NUM_BOXES]) {
    double ft = (double)frame * 0.125;
    for (int i = 0; i < NUM_SPHERES; i++) {
        double fi = (double)i;
        double phase = ft + fi * 0.45;
        double osc = phase - (double)(int64_t)phase;
        double tri = osc < 0.5 ? osc * 4.0 - 1.0 : 3.0 - osc * 4.0;
        double cx = -1.65 + fi * 0.66 + tri * 0.18;
        double cy = -0.85 + ((i & 1) == 0 ? 0.35 : 0.95) + tri * 0.12;
        double cz = 3.2 + (double)(i % 3) * 1.15 - tri * 0.22;
        double r = 0.48 + (double)(i % 3) * 0.12;
        spheres[i].cx = cx;
        spheres[i].cy = cy;
        spheres[i].cz = cz;
        spheres[i].r = r;
    }

    double shift = ft * 0.25;
    boxes[0].min_x = -2.15 + shift;
    boxes[0].min_y = -1.6;
    boxes[0].min_z = 3.6;
    boxes[0].max_x = -1.25 + shift;
    boxes[0].max_y = 0.45;
    boxes[0].max_z = 4.55;

    boxes[1].min_x = 1.05 - shift;
    boxes[1].min_y = -1.6;
    boxes[1].min_z = 4.4;
    boxes[1].max_x = 2.05 - shift;
    boxes[1].max_y = 0.95;
    boxes[1].max_z = 5.45;
}

static Hit hit_plane_y(Vec3 dir, double py, double ny, Hit cur) {
    if (fabs_d(dir.y) > 1.0e-9) {
        double t = py / dir.y;
        if (t > 0.2 && t < cur.t) {
            cur.t = t;
            cur.nrm = v3(0.0, ny, 0.0);
        }
    }
    return cur;
}

static Hit hit_plane_x(Vec3 dir, double px, double nx, Hit cur) {
    if (fabs_d(dir.x) > 1.0e-9) {
        double t = px / dir.x;
        if (t > 0.2 && t < cur.t) {
            cur.t = t;
            cur.nrm = v3(nx, 0.0, 0.0);
        }
    }
    return cur;
}

static Hit hit_plane_z(Vec3 dir, double pz, double nz, Hit cur) {
    if (fabs_d(dir.z) > 1.0e-9) {
        double t = pz / dir.z;
        if (t > 0.2 && t < cur.t) {
            cur.t = t;
            cur.nrm = v3(0.0, 0.0, nz);
        }
    }
    return cur;
}

static Hit hit_sphere(Vec3 dir, Sphere s, Hit cur) {
    double b = -(dir.x * s.cx + dir.y * s.cy + dir.z * s.cz);
    double c = s.cx * s.cx + s.cy * s.cy + s.cz * s.cz - s.r * s.r;
    double disc = b * b - c;
    if (disc > 0.0) {
        double sd = sqrt(disc);
        double t0 = -b - sd;
        double t = t0 > 0.2 ? t0 : -b + sd;
        if (t > 0.2 && t < cur.t) {
            double hx = dir.x * t - s.cx;
            double hy = dir.y * t - s.cy;
            double hz = dir.z * t - s.cz;
            double inv_r = 1.0 / s.r;
            cur.t = t;
            cur.nrm = v3(hx * inv_r, hy * inv_r, hz * inv_r);
        }
    }
    return cur;
}

static Hit hit_box(Vec3 dir, Box b, Hit cur) {
    double ix = safe_inv(dir.x);
    double iy = safe_inv(dir.y);
    double iz = safe_inv(dir.z);

    double tx1 = b.min_x * ix;
    double tx2 = b.max_x * ix;
    double tmin_x = tx1 < tx2 ? tx1 : tx2;
    double tmax_x = tx1 > tx2 ? tx1 : tx2;

    double ty1 = b.min_y * iy;
    double ty2 = b.max_y * iy;
    double tmin_y = ty1 < ty2 ? ty1 : ty2;
    double tmax_y = ty1 > ty2 ? ty1 : ty2;

    double tz1 = b.min_z * iz;
    double tz2 = b.max_z * iz;
    double tmin_z = tz1 < tz2 ? tz1 : tz2;
    double tmax_z = tz1 > tz2 ? tz1 : tz2;

    double t_enter = tmin_x;
    int axis = 0;
    if (tmin_y > t_enter) {
        t_enter = tmin_y;
        axis = 1;
    }
    if (tmin_z > t_enter) {
        t_enter = tmin_z;
        axis = 2;
    }

    double t_exit = tmax_x < tmax_y ? tmax_x : tmax_y;
    if (tmax_z < t_exit) {
        t_exit = tmax_z;
    }

    if (t_exit >= t_enter && t_enter > 0.2 && t_enter < cur.t) {
        cur.t = t_enter;
        if (axis == 0) {
            cur.nrm = v3(dir.x > 0.0 ? -1.0 : 1.0, 0.0, 0.0);
        } else if (axis == 1) {
            cur.nrm = v3(0.0, dir.y > 0.0 ? -1.0 : 1.0, 0.0);
        } else {
            cur.nrm = v3(0.0, 0.0, dir.z > 0.0 ? -1.0 : 1.0);
        }
    }
    return cur;
}

static void render_gbuffer(
    const Sphere spheres[NUM_SPHERES],
    const Box boxes[NUM_BOXES],
    SsaoBuffers *buf
) {
    for (int py = 0; py < IMG_H; py++) {
        double ry = (CAM_CY - ((double)py + 0.5)) / CAM_FY;
        int row = py * IMG_W;
        for (int px = 0; px < IMG_W; px++) {
            double rx = ((double)px + 0.5 - CAM_CX) / CAM_FX;
            Vec3 dir = vnorm(v3(rx, ry, 1.0));

            Hit h;
            h.t = INF_D;
            h.nrm = v3(0.0, 0.0, -1.0);

            h = hit_plane_y(dir, -1.6, 1.0, h);
            h = hit_plane_y(dir, 2.4, -1.0, h);
            h = hit_plane_x(dir, -2.8, 1.0, h);
            h = hit_plane_x(dir, 2.8, -1.0, h);
            h = hit_plane_z(dir, 7.2, -1.0, h);

            for (int i = 0; i < NUM_SPHERES; i++) {
                h = hit_sphere(dir, spheres[i], h);
            }
            for (int i = 0; i < NUM_BOXES; i++) {
                h = hit_box(dir, boxes[i], h);
            }

            int idx = row + px;
            double px_v = dir.x * h.t;
            double py_v = dir.y * h.t;
            double pz_v = dir.z * h.t;
            buf->pos_x[idx] = px_v;
            buf->pos_y[idx] = py_v;
            buf->pos_z[idx] = pz_v;
            buf->nrm_x[idx] = h.nrm.x;
            buf->nrm_y[idx] = h.nrm.y;
            buf->nrm_z[idx] = h.nrm.z;
            buf->depth[idx] = pz_v;
        }
    }
}

static int64_t compute_ssao_pass(
    const KernelTbl *kt,
    const NoiseTbl *nt,
    SsaoBuffers *buf
) {
    int64_t occluded_count = 0;
    double inv_kernel = 1.0 / (double)KERNEL_N;

    for (int py = 0; py < IMG_H; py++) {
        int row = py * IMG_W;
        int ny_idx = (py & 3) * 4;
        for (int px = 0; px < IMG_W; px++) {
            int idx = row + px;
            Vec3 p = v3(buf->pos_x[idx], buf->pos_y[idx], buf->pos_z[idx]);
            Vec3 n = v3(buf->nrm_x[idx], buf->nrm_y[idx], buf->nrm_z[idx]);
            double z_c = buf->depth[idx];

            int nidx = ny_idx + (px & 3);
            Vec3 rvec = v3(nt->nx[nidx], nt->ny[nidx], 0.0);
            double rn = vdot(rvec, n);
            Vec3 t_raw = v3(rvec.x - n.x * rn, rvec.y - n.y * rn, rvec.z - n.z * rn);
            Vec3 tangent = vnorm(t_raw);
            Vec3 bitangent = vcross(n, tangent);

            double occ = 0.0;
            for (int s = 0; s < KERNEL_N; s++) {
                double kx = kt->kx[s];
                double ky = kt->ky[s];
                double kz = kt->kz[s];

                double ox = tangent.x * kx + bitangent.x * ky + n.x * kz;
                double oy = tangent.y * kx + bitangent.y * ky + n.y * kz;
                double oz = tangent.z * kx + bitangent.z * ky + n.z * kz;

                double sx = p.x + ox * SSAO_RADIUS;
                double sy = p.y + oy * SSAO_RADIUS;
                double sz = p.z + oz * SSAO_RADIUS;

                if (sz > 0.25) {
                    double inv_sz = 1.0 / sz;
                    int u = (int)(sx * CAM_FX * inv_sz + CAM_CX);
                    int v = (int)(CAM_CY - sy * CAM_FY * inv_sz);
                    if (u >= 0 && u < IMG_W && v >= 0 && v < IMG_H) {
                        double sample_z = buf->depth[v * IMG_W + u];
                        double dz = fabs_d(z_c - sample_z);
                        double range_w = dz < 1.0e-6 ? 1.0 : fclamp(SSAO_RADIUS / dz, 0.0, 1.0);
                        if (sample_z + SSAO_BIAS < sz) {
                            occ = occ + range_w;
                            occluded_count = occluded_count + 1;
                        }
                    }
                }
            }
            buf->ao_raw[idx] = 1.0 - occ * inv_kernel;
        }
    }
    return occluded_count;
}

static void bilateral_blur_5x5(SsaoBuffers *buf) {
    for (int py = 0; py < IMG_H; py++) {
        int row = py * IMG_W;
        for (int px = 0; px < IMG_W; px++) {
            int idx = row + px;
            double z_c = buf->depth[idx];
            double nx_c = buf->nrm_x[idx];
            double ny_c = buf->nrm_y[idx];
            double nz_c = buf->nrm_z[idx];

            double w_sum = 0.0;
            double ao_sum = 0.0;

            for (int dy = -BLUR_R; dy <= BLUR_R; dy++) {
                int qy = clamp_i(py + dy, 0, IMG_H - 1);
                int qrow = qy * IMG_W;
                int dy2 = dy * dy;
                for (int dx = -BLUR_R; dx <= BLUR_R; dx++) {
                    int qx = clamp_i(px + dx, 0, IMG_W - 1);
                    int qidx = qrow + qx;

                    double dz = buf->depth[qidx] - z_c;
                    double w_depth = fast_exp(-(dz * dz) * INV_2_SIGMA_Z2);

                    double ndot = nx_c * buf->nrm_x[qidx]
                                  + ny_c * buf->nrm_y[qidx]
                                  + nz_c * buf->nrm_z[qidx];
                    double nc = fclamp(ndot, 0.0, 1.0);
                    double nc2 = nc * nc;
                    double w_nrm = nc2 * nc2;

                    double w = SPAT_W[dx * dx + dy2] * w_depth * w_nrm;
                    w_sum = w_sum + w;
                    ao_sum = ao_sum + buf->ao_raw[qidx] * w;
                }
            }
            buf->ao_blur[idx] = w_sum > 1.0e-12 ? ao_sum / w_sum : buf->ao_raw[idx];
        }
    }
}

int main(void) {
    SsaoBuffers buf;
    buf.pos_x = (double *)calloc((size_t)PIXELS, sizeof(double));
    buf.pos_y = (double *)calloc((size_t)PIXELS, sizeof(double));
    buf.pos_z = (double *)calloc((size_t)PIXELS, sizeof(double));
    buf.nrm_x = (double *)calloc((size_t)PIXELS, sizeof(double));
    buf.nrm_y = (double *)calloc((size_t)PIXELS, sizeof(double));
    buf.nrm_z = (double *)calloc((size_t)PIXELS, sizeof(double));
    buf.depth = (double *)calloc((size_t)PIXELS, sizeof(double));
    buf.ao_raw = (double *)calloc((size_t)PIXELS, sizeof(double));
    buf.ao_blur = (double *)calloc((size_t)PIXELS, sizeof(double));

    if (!buf.pos_x || !buf.pos_y || !buf.pos_z || !buf.nrm_x || !buf.nrm_y
        || !buf.nrm_z || !buf.depth || !buf.ao_raw || !buf.ao_blur) {
        return 1;
    }

    KernelTbl kt;
    NoiseTbl nt;
    init_kernel(&kt);
    init_noise(&nt);

    uint64_t fnv = FNV64_OFFSET;
    int64_t total_occluded = 0;
    double raw_sum = 0.0;
    double blur_sum = 0.0;

    for (int f = 0; f < N_FRAMES; f++) {
        Sphere spheres[NUM_SPHERES];
        Box boxes[NUM_BOXES];
        build_scene(f, spheres, boxes);
        render_gbuffer(spheres, boxes, &buf);
        total_occluded = total_occluded + compute_ssao_pass(&kt, &nt, &buf);
        bilateral_blur_5x5(&buf);

        double f_raw = 0.0;
        double f_blur = 0.0;
        for (int i = 0; i < PIXELS; i++) {
            f_raw = f_raw + buf.ao_raw[i];
            f_blur = f_blur + buf.ao_blur[i];
        }
        raw_sum = raw_sum + f_raw;
        blur_sum = blur_sum + f_blur;

        fnv = fnv64_f64_slice(fnv, buf.depth, PIXELS);
        fnv = fnv64_f64_slice(fnv, buf.ao_raw, PIXELS);
        fnv = fnv64_f64_slice(fnv, buf.ao_blur, PIXELS);
    }

    uint64_t raw_bits = f64_to_u64_bits(raw_sum);
    uint64_t blur_bits = f64_to_u64_bits(blur_sum);

    printf("render_ssao_bilateral_blur w=%d h=%d frames=%d samples=%d blur=5x5 "
           "occluded=%lld raw_bits=%016llx blur_bits=%016llx checksum=%016llx\n",
           IMG_W, IMG_H, N_FRAMES, KERNEL_N,
           (long long)total_occluded,
           (unsigned long long)raw_bits,
           (unsigned long long)blur_bits,
           (unsigned long long)fnv);

    free(buf.pos_x);
    free(buf.pos_y);
    free(buf.pos_z);
    free(buf.nrm_x);
    free(buf.nrm_y);
    free(buf.nrm_z);
    free(buf.depth);
    free(buf.ao_raw);
    free(buf.ao_blur);
    return 0;
}
