/* VROOOM-Style Screen-Space Ambient Occlusion + Edge-Preserving Bilateral Blur
 * + 3-Cascade Shadow Map Sampling + 1-Bounce SSGI (C99 Reference Benchmark).
 *
 * Self-contained, deterministic, zero-UB C99 implementation matching
 * vrooom_ssao_bilateral_gi.zed bit-for-bit.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    IMG_W = 256,
    IMG_H = 192,
    NPIX = IMG_W * IMG_H,
    CSM_C = 3,
    CSM_S = 64,
    CSM_N = CSM_S * CSM_S,
    K_N = 16,
    BLUR_R = 4,
    NUM_SPHERES = 4,
    NUM_BOXES = 3
};

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    int hit;
    double t;
    Vec3 nrm;
    Vec3 alb;
} Hit;

typedef struct {
    Vec3 pos;
    Vec3 right;
    Vec3 up;
    Vec3 fwd;
    double fx;
    double fy;
    double cx;
    double cy;
} Camera;

typedef struct {
    Vec3 sun_dir;
    Vec3 l_right;
    Vec3 l_up;
    double c_cx[CSM_C];
    double c_cy[CSM_C];
    double c_cz[CSM_C];
    double c_ext[CSM_C];
    double c_split[CSM_C];
    double c_bias[CSM_C];
} CascadeRig;

typedef struct {
    double *g_pos;
    double *g_wpos;
    double *g_nrm;
    double *g_wnrm;
    double *g_alb;
    double *g_depth;
    double *csm;
    double *ao_a;
    double *ao_b;
    double *gi_a;
    double *gi_b;
    int64_t stats[16];
} Pipeline;

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 v3_add(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 v3_sub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 v3_mul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline double v3_dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }

static inline Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static inline double clamp_f(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static inline int clamp_i(int v, int lo, int hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static inline double abs_f(double v) { return v < 0.0 ? 0.0 - v : v; }

static inline Vec3 v3_norm(Vec3 v) {
    double l2 = v3_dot(v, v);
    if (l2 <= 1.0e-18) {
        return v3(0.0, 1.0, 0.0);
    }
    double inv = 1.0 / sqrt(l2);
    return v3(v.x * inv, v.y * inv, v.z * inv);
}

/* Deterministic degree-11 polynomial sine (zero libm transcendental drift). */
static double poly_sin(double x_in) {
    const double pi = 3.14159265358979323846;
    const double hp = 1.57079632679489661923;
    double x = x_in;
    while (x > pi || x < 0.0 - pi) {
        x = x > pi ? x - 6.28318530717958647692 : x + 6.28318530717958647692;
    }
    double xf = x > hp ? pi - x : (x < 0.0 - hp ? 0.0 - pi - x : x);
    double sq = xf * xf;
    double p1 = 0.0000027557319223985893 + sq * (0.0 - 0.00000002505210838544172);
    double p3 = 0.008333333333333333 + sq * (0.0 - 0.0001984126984126984 + sq * p1);
    return xf * (1.0 + sq * (0.0 - 0.16666666666666666 + sq * p3));
}

static inline double pcos(double x) { return poly_sin(x + 1.57079632679489661923); }

/* Deterministic rational exp(-u) for u >= 0 (100% IEEE-754 bit-exact). */
static inline double exp_neg(double u) {
    double d = 1.0 + u * (1.0 + u * (0.5 + u * (0.16666666666666666 + u * 0.041666666666666664)));
    return 1.0 / d;
}

static inline int q8(double v) {
    return clamp_i((int)floor(clamp_f(v, 0.0, 1.0) * 255.0 + 0.5), 0, 255);
}

static inline void fnv_u24(int64_t *hi_p, int64_t *lo_p, int64_t v) {
    int64_t hi = *hi_p;
    int64_t lo = *lo_p;
    for (int k = 0; k < 3; k++) {
        int64_t byte = (v >> ((2 - k) * 8)) & 255;
        int64_t x = lo ^ byte;
        int64_t nh = (hi * 435 + ((x * 435) >> 32) + (x & 16777215) * 256) & 4294967295LL;
        int64_t nl = (x * 435) & 4294967295LL;
        hi = nh;
        lo = nl;
    }
    *hi_p = hi;
    *lo_p = lo;
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static void init_kernel_and_noise(double *kern, double *noise, double *spat_w) {
    int64_t s = 13374209LL;
    for (int k = 0; k < K_N; k++) {
        s = lcg_next(s);
        double u1 = (double)s / 2147483647.0;
        s = lcg_next(s);
        double u2 = (double)s / 2147483647.0;
        s = lcg_next(s);
        double u3 = (double)s / 2147483647.0;
        Vec3 dir = v3_norm(v3(u1 * 2.0 - 1.0, u2 * 2.0 - 1.0, u3 * 0.9 + 0.1));
        double t = (double)(k + 1) / (double)K_N;
        double sc = 0.12 + 0.88 * t * t;
        kern[k * 3 + 0] = dir.x * sc;
        kern[k * 3 + 1] = dir.y * sc;
        kern[k * 3 + 2] = dir.z * sc;
    }
    for (int i = 0; i < 16; i++) {
        s = lcg_next(s);
        double ang = ((double)s / 2147483647.0) * 6.28318530717958647692;
        noise[i * 2 + 0] = pcos(ang);
        noise[i * 2 + 1] = poly_sin(ang);
    }
    double inv2s = 1.0 / (2.0 * 2.2 * 2.2);
    for (int d = 0; d <= BLUR_R; d++) {
        spat_w[d] = exp_neg((double)(d * d) * inv2s);
    }
}

static void build_scene(double ang, double *spheres, double *boxes) {
    double sp[NUM_SPHERES * 7] = {
        0.18 * pcos(ang), 0.22 + 0.12 * poly_sin(ang * 2.0), 0.18 * poly_sin(ang), 0.78, 0.92, 0.72, 0.28,
        1.85 * pcos(ang + 0.5), 0.08 + 0.22 * poly_sin(ang + 0.5), 1.85 * poly_sin(ang + 0.5), 0.52, 0.24, 0.52, 0.90,
        1.95 * pcos(ang + 2.6), 0.02 + 0.18 * pcos(ang + 2.6), 1.95 * poly_sin(ang + 2.6), 0.48, 0.88, 0.28, 0.26,
        1.75 * pcos(ang + 4.7), 0.14 - 0.16 * poly_sin(ang + 4.7), 1.75 * poly_sin(ang + 4.7), 0.44, 0.22, 0.78, 0.46
    };
    double bx[NUM_BOXES * 9] = {
        -1.15, -1.00, -1.15,  1.15, -0.58,  1.15, 0.58, 0.60, 0.66,
        -2.75, -1.00, -2.85, -1.95,  1.85, -2.05, 0.84, 0.80, 0.72,
         1.45, -1.00, -2.55,  2.55,  0.45, -1.45, 0.82, 0.62, 0.32
    };
    memcpy(spheres, sp, sizeof(sp));
    memcpy(boxes, bx, sizeof(bx));
}

static Hit trace_scene(Vec3 ro, Vec3 rd, double t_max, const double *spheres, const double *boxes) {
    Hit h;
    h.hit = 0;
    h.t = t_max;
    h.nrm = v3(0.0, 1.0, 0.0);
    h.alb = v3(0.0, 0.0, 0.0);

    /* Floor plane y = -1.0 */
    if (abs_f(rd.y) > 1.0e-9) {
        double t = (-1.0 - ro.y) / rd.y;
        if (t > 1.0e-4 && t < h.t) {
            double wx = ro.x + rd.x * t;
            double wz = ro.z + rd.z * t;
            if (wx >= -6.5 && wx <= 6.5 && wz >= -6.5 && wz <= 6.5) {
                int chk = ((int)floor(wx * 1.25) + (int)floor(wz * 1.25)) & 1;
                h.hit = 1;
                h.t = t;
                h.nrm = rd.y < 0.0 ? v3(0.0, 1.0, 0.0) : v3(0.0, -1.0, 0.0);
                h.alb = chk == 0 ? v3(0.76, 0.72, 0.65) : v3(0.42, 0.45, 0.50);
            }
        }
    }

    /* Back architectural wall z = -4.2 */
    if (abs_f(rd.z) > 1.0e-9) {
        double t = (-4.2 - ro.z) / rd.z;
        if (t > 1.0e-4 && t < h.t) {
            double wx = ro.x + rd.x * t;
            double wy = ro.y + rd.y * t;
            if (wx >= -4.5 && wx <= 4.5 && wy >= -1.0 && wy <= 3.6) {
                h.hit = 1;
                h.t = t;
                h.nrm = rd.z < 0.0 ? v3(0.0, 0.0, 1.0) : v3(0.0, 0.0, -1.0);
                h.alb = v3(0.80, 0.44, 0.34);
            }
        }
    }

    /* Left colonnade wall x = -3.8 */
    if (abs_f(rd.x) > 1.0e-9) {
        double t = (-3.8 - ro.x) / rd.x;
        if (t > 1.0e-4 && t < h.t) {
            double wy = ro.y + rd.y * t;
            double wz = ro.z + rd.z * t;
            if (wz >= -4.2 && wz <= 4.0 && wy >= -1.0 && wy <= 3.6) {
                h.hit = 1;
                h.t = t;
                h.nrm = rd.x < 0.0 ? v3(1.0, 0.0, 0.0) : v3(-1.0, 0.0, 0.0);
                h.alb = v3(0.42, 0.68, 0.54);
            }
        }
    }

    /* 4 analytical spheres */
    for (int i = 0; i < NUM_SPHERES; i++) {
        int o = i * 7;
        Vec3 oc = v3(ro.x - spheres[o], ro.y - spheres[o + 1], ro.z - spheres[o + 2]);
        double rad = spheres[o + 3];
        double b = v3_dot(oc, rd);
        double c = v3_dot(oc, oc) - rad * rad;
        double disc = b * b - c;
        if (disc > 0.0) {
            double sd = sqrt(disc);
            double t = (0.0 - b) - sd;
            if (t <= 1.0e-4) {
                t = (0.0 - b) + sd;
            }
            if (t > 1.0e-4 && t < h.t) {
                Vec3 hp = v3_add(ro, v3_mul(rd, t));
                h.hit = 1;
                h.t = t;
                h.nrm = v3_norm(v3(hp.x - spheres[o], hp.y - spheres[o + 1], hp.z - spheres[o + 2]));
                h.alb = v3(spheres[o + 4], spheres[o + 5], spheres[o + 6]);
            }
        }
    }

    /* 3 axis-aligned boxes */
    for (int i = 0; i < NUM_BOXES; i++) {
        int o = i * 9;
        double tmin = 1.0e-4;
        double tmax = h.t;
        int axis = -1;
        double sign = 1.0;

        if (abs_f(rd.x) < 1.0e-9) {
            if (ro.x < boxes[o] || ro.x > boxes[o + 3]) continue;
        } else {
            double inv = 1.0 / rd.x;
            double t0 = (boxes[o] - ro.x) * inv;
            double t1 = (boxes[o + 3] - ro.x) * inv;
            double sg = -1.0;
            if (t0 > t1) { double tmp = t0; t0 = t1; t1 = tmp; sg = 1.0; }
            if (t0 > tmin) { tmin = t0; axis = 0; sign = sg; }
            if (t1 < tmax) { tmax = t1; }
            if (tmin > tmax) continue;
        }
        if (abs_f(rd.y) < 1.0e-9) {
            if (ro.y < boxes[o + 1] || ro.y > boxes[o + 4]) continue;
        } else {
            double inv = 1.0 / rd.y;
            double t0 = (boxes[o + 1] - ro.y) * inv;
            double t1 = (boxes[o + 4] - ro.y) * inv;
            double sg = -1.0;
            if (t0 > t1) { double tmp = t0; t0 = t1; t1 = tmp; sg = 1.0; }
            if (t0 > tmin) { tmin = t0; axis = 1; sign = sg; }
            if (t1 < tmax) { tmax = t1; }
            if (tmin > tmax) continue;
        }
        if (abs_f(rd.z) < 1.0e-9) {
            if (ro.z < boxes[o + 2] || ro.z > boxes[o + 5]) continue;
        } else {
            double inv = 1.0 / rd.z;
            double t0 = (boxes[o + 2] - ro.z) * inv;
            double t1 = (boxes[o + 5] - ro.z) * inv;
            double sg = -1.0;
            if (t0 > t1) { double tmp = t0; t0 = t1; t1 = tmp; sg = 1.0; }
            if (t0 > tmin) { tmin = t0; axis = 2; sign = sg; }
            if (t1 < tmax) { tmax = t1; }
            if (tmin > tmax) continue;
        }

        if (axis >= 0 && tmin < h.t) {
            h.hit = 1;
            h.t = tmin;
            h.nrm = axis == 0 ? v3(sign, 0.0, 0.0) : (axis == 1 ? v3(0.0, sign, 0.0) : v3(0.0, 0.0, sign));
            h.alb = v3(boxes[o + 6], boxes[o + 7], boxes[o + 8]);
        }
    }

    return h;
}

static void pass_gbuffer(Pipeline *pl, const Camera *cam, const double *spheres, const double *boxes) {
    int64_t hits = pl->stats[0];
    for (int y = 0; y < IMG_H; y++) {
        double sy = (cam->cy - ((double)y + 0.5)) / cam->fy;
        for (int x = 0; x < IMG_W; x++) {
            int p = y * IMG_W + x;
            int p3 = p * 3;
            double sx = (((double)x + 0.5) - cam->cx) / cam->fx;
            Vec3 vdir = v3_norm(v3(sx, sy, 1.0));
            Vec3 wdir = v3_norm(v3_add(v3_add(v3_mul(cam->right, vdir.x), v3_mul(cam->up, vdir.y)),
                                       v3_mul(cam->fwd, vdir.z)));
            Hit h = trace_scene(cam->pos, wdir, 24.0, spheres, boxes);
            if (h.hit) {
                hits++;
                Vec3 wp = v3_add(cam->pos, v3_mul(wdir, h.t));
                Vec3 dp = v3_sub(wp, cam->pos);
                double vx = v3_dot(dp, cam->right);
                double vy = v3_dot(dp, cam->up);
                double vz = v3_dot(dp, cam->fwd);
                double vnx = v3_dot(h.nrm, cam->right);
                double vny = v3_dot(h.nrm, cam->up);
                double vnz = v3_dot(h.nrm, cam->fwd);
                pl->g_pos[p3 + 0] = vx;
                pl->g_pos[p3 + 1] = vy;
                pl->g_pos[p3 + 2] = vz;
                pl->g_wpos[p3 + 0] = wp.x;
                pl->g_wpos[p3 + 1] = wp.y;
                pl->g_wpos[p3 + 2] = wp.z;
                pl->g_nrm[p3 + 0] = vnx;
                pl->g_nrm[p3 + 1] = vny;
                pl->g_nrm[p3 + 2] = vnz;
                pl->g_wnrm[p3 + 0] = h.nrm.x;
                pl->g_wnrm[p3 + 1] = h.nrm.y;
                pl->g_wnrm[p3 + 2] = h.nrm.z;
                pl->g_alb[p3 + 0] = h.alb.x;
                pl->g_alb[p3 + 1] = h.alb.y;
                pl->g_alb[p3 + 2] = h.alb.z;
                pl->g_depth[p] = vz;
            } else {
                pl->g_depth[p] = 0.0;
                pl->g_pos[p3 + 0] = 0.0;
                pl->g_pos[p3 + 1] = 0.0;
                pl->g_pos[p3 + 2] = 0.0;
                pl->g_nrm[p3 + 0] = 0.0;
                pl->g_nrm[p3 + 1] = 0.0;
                pl->g_nrm[p3 + 2] = 1.0;
                pl->g_alb[p3 + 0] = 0.0;
                pl->g_alb[p3 + 1] = 0.0;
                pl->g_alb[p3 + 2] = 0.0;
            }
        }
    }
    pl->stats[0] = hits;
}

static void pass_csm(Pipeline *pl, const CascadeRig *rig, const double *spheres, const double *boxes) {
    int64_t writes = pl->stats[1];
    Vec3 ray_dir = v3_mul(rig->sun_dir, -1.0);
    for (int c = 0; c < CSM_C; c++) {
        Vec3 ctr = v3(rig->c_cx[c], rig->c_cy[c], rig->c_cz[c]);
        double ext = rig->c_ext[c];
        int base = c * CSM_N;
        for (int v = 0; v < CSM_S; v++) {
            double nv = (1.0 - 2.0 * (((double)v + 0.5) / (double)CSM_S)) * ext;
            for (int u = 0; u < CSM_S; u++) {
                double nu = (2.0 * (((double)u + 0.5) / (double)CSM_S) - 1.0) * ext;
                Vec3 ro = v3_add(ctr, v3_add(v3_add(v3_mul(rig->l_right, nu), v3_mul(rig->l_up, nv)),
                                             v3_mul(rig->sun_dir, 12.0)));
                Hit h = trace_scene(ro, ray_dir, 26.0, spheres, boxes);
                if (h.hit) {
                    pl->csm[base + v * CSM_S + u] = h.t;
                    writes++;
                } else {
                    pl->csm[base + v * CSM_S + u] = 26.0;
                }
            }
        }
    }
    pl->stats[1] = writes;
}

static void pass_ssao_gi(Pipeline *pl, const Camera *cam, const double *kern, const double *noise) {
    const double radius = 0.55;
    const double bias = 0.025;
    const double gi_radius = 0.85;
    int64_t samples = pl->stats[2];
    int64_t occluded = pl->stats[3];

    for (int y = 0; y < IMG_H; y++) {
        for (int x = 0; x < IMG_W; x++) {
            int p = y * IMG_W + x;
            int p3 = p * 3;
            double dz0 = pl->g_depth[p];
            if (dz0 <= 0.0) {
                pl->ao_a[p] = 1.0;
                pl->gi_a[p3 + 0] = 0.0;
                pl->gi_a[p3 + 1] = 0.0;
                pl->gi_a[p3 + 2] = 0.0;
                continue;
            }
            Vec3 pos = v3(pl->g_pos[p3], pl->g_pos[p3 + 1], pl->g_pos[p3 + 2]);
            Vec3 nrm = v3(pl->g_nrm[p3], pl->g_nrm[p3 + 1], pl->g_nrm[p3 + 2]);
            int ni = ((y & 3) * 4 + (x & 3)) * 2;
            Vec3 rvec = v3(noise[ni], noise[ni + 1], 0.0);
            Vec3 tan_raw = v3_sub(rvec, v3_mul(nrm, v3_dot(rvec, nrm)));
            double tl2 = v3_dot(tan_raw, tan_raw);
            Vec3 tang = tl2 > 1.0e-12 ? v3_mul(tan_raw, 1.0 / sqrt(tl2))
                                      : v3_norm(v3_cross(nrm, abs_f(nrm.y) < 0.9 ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0)));
            Vec3 bitang = v3_cross(nrm, tang);

            double occ = 0.0;
            double gir = 0.0, gig = 0.0, gib = 0.0;
            for (int k = 0; k < K_N; k++) {
                double kx = kern[k * 3 + 0];
                double ky = kern[k * 3 + 1];
                double kz = kern[k * 3 + 2];
                Vec3 sdir = v3_add(v3_add(v3_mul(tang, kx), v3_mul(bitang, ky)), v3_mul(nrm, kz));
                Vec3 sp = v3_add(pos, v3_mul(sdir, radius));
                samples++;
                if (sp.z <= 0.08) {
                    continue;
                }
                int su = clamp_i((int)floor(cam->cx + (sp.x / sp.z) * cam->fx), 0, IMG_W - 1);
                int sv = clamp_i((int)floor(cam->cy - (sp.y / sp.z) * cam->fy), 0, IMG_H - 1);
                int q = sv * IMG_W + su;
                double qz = pl->g_depth[q];
                if (qz <= 0.0) {
                    continue;
                }
                double diff_z = abs_f(pos.z - qz);
                double rc = clamp_f(radius / (diff_z + 1.0e-4), 0.0, 1.0);
                double rcs = rc * rc * (3.0 - 2.0 * rc);
                if (qz <= sp.z - bias) {
                    occ += rcs;
                    occluded++;
                }
                if (diff_z < gi_radius) {
                    double gw = clamp_f(1.0 - diff_z / gi_radius, 0.0, 1.0) * clamp_f(kz, 0.0, 1.0);
                    int q3 = q * 3;
                    gir += pl->g_alb[q3 + 0] * gw;
                    gig += pl->g_alb[q3 + 1] * gw;
                    gib += pl->g_alb[q3 + 2] * gw;
                }
            }
            double inv_k = 1.0 / (double)K_N;
            pl->ao_a[p] = clamp_f(1.0 - occ * inv_k, 0.0, 1.0);
            pl->gi_a[p3 + 0] = gir * inv_k;
            pl->gi_a[p3 + 1] = gig * inv_k;
            pl->gi_a[p3 + 2] = gib * inv_k;
        }
    }
    pl->stats[2] = samples;
    pl->stats[3] = occluded;
}

static void pass_bilateral_dir(Pipeline *pl, const double *spat_w, int horiz) {
    const double inv2sz = 1.0 / (2.0 * 0.28 * 0.28);
    const double *ao_src = horiz ? pl->ao_a : pl->ao_b;
    const double *gi_src = horiz ? pl->gi_a : pl->gi_b;
    double *ao_dst = horiz ? pl->ao_b : pl->ao_a;
    double *gi_dst = horiz ? pl->gi_b : pl->gi_a;
    int64_t taps = pl->stats[4];

    for (int y = 0; y < IMG_H; y++) {
        for (int x = 0; x < IMG_W; x++) {
            int p = y * IMG_W + x;
            int p3 = p * 3;
            double z0 = pl->g_depth[p];
            if (z0 <= 0.0) {
                ao_dst[p] = 1.0;
                gi_dst[p3 + 0] = 0.0;
                gi_dst[p3 + 1] = 0.0;
                gi_dst[p3 + 2] = 0.0;
                continue;
            }
            double nx0 = pl->g_nrm[p3 + 0];
            double ny0 = pl->g_nrm[p3 + 1];
            double nz0 = pl->g_nrm[p3 + 2];
            double w_sum = 0.0;
            double ao_sum = 0.0;
            double gr_sum = 0.0, gg_sum = 0.0, gb_sum = 0.0;
            for (int d = -BLUR_R; d <= BLUR_R; d++) {
                int qx = horiz ? clamp_i(x + d, 0, IMG_W - 1) : x;
                int qy = horiz ? y : clamp_i(y + d, 0, IMG_H - 1);
                int q = qy * IMG_W + qx;
                taps++;
                double zq = pl->g_depth[q];
                if (zq <= 0.0) {
                    continue;
                }
                int q3 = q * 3;
                double dz = zq - z0;
                double wz = exp_neg(dz * dz * inv2sz);
                double nd = clamp_f(nx0 * pl->g_nrm[q3 + 0] + ny0 * pl->g_nrm[q3 + 1] + nz0 * pl->g_nrm[q3 + 2],
                                    0.0, 1.0);
                double nd2 = nd * nd;
                double wn = nd2 * nd2;
                int ad = d < 0 ? -d : d;
                double w = spat_w[ad] * wz * wn;
                w_sum += w;
                ao_sum += ao_src[q] * w;
                gr_sum += gi_src[q3 + 0] * w;
                gg_sum += gi_src[q3 + 1] * w;
                gb_sum += gi_src[q3 + 2] * w;
            }
            if (w_sum > 1.0e-12) {
                double iw = 1.0 / w_sum;
                ao_dst[p] = ao_sum * iw;
                gi_dst[p3 + 0] = gr_sum * iw;
                gi_dst[p3 + 1] = gg_sum * iw;
                gi_dst[p3 + 2] = gb_sum * iw;
            } else {
                ao_dst[p] = ao_src[p];
                gi_dst[p3 + 0] = gi_src[p3 + 0];
                gi_dst[p3 + 1] = gi_src[p3 + 1];
                gi_dst[p3 + 2] = gi_src[p3 + 2];
            }
        }
    }
    pl->stats[4] = taps;
}

static inline double aces_tone(double x) {
    double a = x * (2.51 * x + 0.03);
    double b = x * (2.43 * x + 0.59) + 0.14;
    return clamp_f(a / b, 0.0, 1.0);
}

static void pass_csm_composite(Pipeline *pl, const Camera *cam, const CascadeRig *rig) {
    int64_t c0_px = pl->stats[5];
    int64_t c1_px = pl->stats[6];
    int64_t c2_px = pl->stats[7];
    int64_t sh_px = pl->stats[8];
    int64_t fb_hi = pl->stats[9], fb_lo = pl->stats[10];
    int64_t ao_hi = pl->stats[11], ao_lo = pl->stats[12];
    int64_t cs_hi = pl->stats[13], cs_lo = pl->stats[14];

    for (int y = 0; y < IMG_H; y++) {
        for (int x = 0; x < IMG_W; x++) {
            int p = y * IMG_W + x;
            int p3 = p * 3;
            double z0 = pl->g_depth[p];
            if (z0 <= 0.0) {
                double tsky = (double)y / (double)IMG_H;
                int sr = q8(0.10 + 0.16 * (1.0 - tsky));
                int sg = q8(0.14 + 0.24 * (1.0 - tsky));
                int sb = q8(0.24 + 0.34 * (1.0 - tsky));
                int64_t rgb = ((int64_t)sr << 16) | ((int64_t)sg << 8) | (int64_t)sb;
                fnv_u24(&fb_hi, &fb_lo, rgb);
                fnv_u24(&ao_hi, &ao_lo, 255);
                fnv_u24(&cs_hi, &cs_lo, 255);
                continue;
            }

            int ci = z0 <= rig->c_split[0] ? 0 : (z0 <= rig->c_split[1] ? 1 : 2);
            if (ci == 0) c0_px++;
            else if (ci == 1) c1_px++;
            else c2_px++;

            Vec3 wp = v3(pl->g_wpos[p3], pl->g_wpos[p3 + 1], pl->g_wpos[p3 + 2]);
            Vec3 wn = v3(pl->g_wnrm[p3], pl->g_wnrm[p3 + 1], pl->g_wnrm[p3 + 2]);
            Vec3 alb = v3(pl->g_alb[p3], pl->g_alb[p3 + 1], pl->g_alb[p3 + 2]);

            Vec3 wp_off = v3_add(wp, v3_mul(wn, rig->c_bias[ci]));
            Vec3 rel = v3(wp_off.x - rig->c_cx[ci], wp_off.y - rig->c_cy[ci], wp_off.z - rig->c_cz[ci]);
            double ext = rig->c_ext[ci];
            double lu = v3_dot(rel, rig->l_right) / ext;
            double lv = v3_dot(rel, rig->l_up) / ext;
            double lz = 12.0 - v3_dot(rel, rig->sun_dir);

            double vis = 1.0;
            if (lu >= -1.0 && lu <= 1.0 && lv >= -1.0 && lv <= 1.0) {
                int tu = clamp_i((int)floor((lu * 0.5 + 0.5) * (double)CSM_S), 0, CSM_S - 1);
                int tv = clamp_i((int)floor((0.5 - lv * 0.5) * (double)CSM_S), 0, CSM_S - 1);
                int base = ci * CSM_N;
                double lit = 0.0;
                for (int dy = -1; dy <= 1; dy++) {
                    int sv = clamp_i(tv + dy, 0, CSM_S - 1);
                    for (int dx = -1; dx <= 1; dx++) {
                        int su = clamp_i(tu + dx, 0, CSM_S - 1);
                        double sm_z = pl->csm[base + sv * CSM_S + su];
                        if (lz <= sm_z + rig->c_bias[ci]) {
                            lit += 1.0;
                        }
                    }
                }
                vis = lit / 9.0;
            }
            if (vis < 0.99) {
                sh_px++;
            }

            double ndotl = clamp_f(v3_dot(wn, rig->sun_dir), 0.0, 1.0);
            Vec3 vdir = v3_norm(v3_sub(cam->pos, wp));
            Vec3 hdir = v3_norm(v3_add(rig->sun_dir, vdir));
            double ndoth = clamp_f(v3_dot(wn, hdir), 0.0, 1.0);
            double s2 = ndoth * ndoth;
            double s4 = s2 * s2;
            double spec = s4 * s4 * 0.28 * vis * ndotl;

            double ao = pl->ao_a[p];
            double hemi = 0.5 + 0.5 * wn.y;
            double amb_r = (0.14 + 0.16 * hemi) * ao;
            double amb_g = (0.16 + 0.18 * hemi) * ao;
            double amb_b = (0.20 + 0.22 * hemi) * ao;

            double gi_r = pl->gi_a[p3 + 0] * 0.45 * ao;
            double gi_g = pl->gi_a[p3 + 1] * 0.45 * ao;
            double gi_b = pl->gi_a[p3 + 2] * 0.45 * ao;

            double cr = alb.x * (ndotl * vis * 1.15 + amb_r + gi_r) + spec;
            double cg = alb.y * (ndotl * vis * 1.08 + amb_g + gi_g) + spec;
            double cb = alb.z * (ndotl * vis * 0.98 + amb_b + gi_b) + spec;

            int r8 = q8(aces_tone(cr));
            int g8 = q8(aces_tone(cg));
            int b8 = q8(aces_tone(cb));
            int64_t rgb = ((int64_t)r8 << 16) | ((int64_t)g8 << 8) | (int64_t)b8;
            fnv_u24(&fb_hi, &fb_lo, rgb);
            fnv_u24(&ao_hi, &ao_lo, q8(ao));
            fnv_u24(&cs_hi, &cs_lo, ((int64_t)ci << 8) | (int64_t)q8(vis));
        }
    }

    pl->stats[5] = c0_px;
    pl->stats[6] = c1_px;
    pl->stats[7] = c2_px;
    pl->stats[8] = sh_px;
    pl->stats[9] = fb_hi;
    pl->stats[10] = fb_lo;
    pl->stats[11] = ao_hi;
    pl->stats[12] = ao_lo;
    pl->stats[13] = cs_hi;
    pl->stats[14] = cs_lo;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) {
            scale = (int)v;
        }
    }
    int frames = scale * 3;

    Pipeline pl;
    pl.g_pos = (double *)calloc((size_t)(NPIX * 3), sizeof(double));
    pl.g_wpos = (double *)calloc((size_t)(NPIX * 3), sizeof(double));
    pl.g_nrm = (double *)calloc((size_t)(NPIX * 3), sizeof(double));
    pl.g_wnrm = (double *)calloc((size_t)(NPIX * 3), sizeof(double));
    pl.g_alb = (double *)calloc((size_t)(NPIX * 3), sizeof(double));
    pl.g_depth = (double *)calloc((size_t)NPIX, sizeof(double));
    pl.csm = (double *)calloc((size_t)(CSM_C * CSM_N), sizeof(double));
    pl.ao_a = (double *)calloc((size_t)NPIX, sizeof(double));
    pl.ao_b = (double *)calloc((size_t)NPIX, sizeof(double));
    pl.gi_a = (double *)calloc((size_t)(NPIX * 3), sizeof(double));
    pl.gi_b = (double *)calloc((size_t)(NPIX * 3), sizeof(double));
    memset(pl.stats, 0, sizeof(pl.stats));
    pl.stats[9] = 3421674724LL;
    pl.stats[10] = 2216829733LL;
    pl.stats[11] = 3421674724LL;
    pl.stats[12] = 2216829733LL;
    pl.stats[13] = 3421674724LL;
    pl.stats[14] = 2216829733LL;

    double kern[K_N * 3];
    double noise[32];
    double spat_w[BLUR_R + 1];
    init_kernel_and_noise(kern, noise, spat_w);

    double spheres[NUM_SPHERES * 7];
    double boxes[NUM_BOXES * 9];

    for (int f = 0; f < frames; f++) {
        double ang = 6.28318530717958647692 * ((double)f / (double)frames);
        build_scene(ang, spheres, boxes);

        Camera cam;
        cam.pos = v3(3.8 * pcos(ang * 0.5 + 0.35), 1.65 + 0.25 * poly_sin(ang), 3.8 * poly_sin(ang * 0.5 + 0.35));
        Vec3 target = v3(0.0, 0.05, -0.35);
        cam.fwd = v3_norm(v3_sub(target, cam.pos));
        cam.right = v3_norm(v3_cross(cam.fwd, v3(0.0, 1.0, 0.0)));
        cam.up = v3_cross(cam.right, cam.fwd);
        cam.fx = 196.0;
        cam.fy = 196.0;
        cam.cx = 128.0;
        cam.cy = 96.0;

        CascadeRig rig;
        rig.sun_dir = v3_norm(v3(0.62, 0.88, 0.45));
        rig.l_right = v3_norm(v3_cross(v3(0.0, 1.0, 0.0), rig.sun_dir));
        rig.l_up = v3_cross(rig.sun_dir, rig.l_right);
        double dists[CSM_C] = {2.2, 4.4, 7.6};
        double exts[CSM_C] = {2.6, 5.2, 9.5};
        double splits[CSM_C] = {3.6, 6.8, 18.0};
        double biases[CSM_C] = {0.04, 0.08, 0.15};
        for (int c = 0; c < CSM_C; c++) {
            Vec3 cc = v3_add(cam.pos, v3_mul(cam.fwd, dists[c]));
            rig.c_cx[c] = cc.x;
            rig.c_cy[c] = cc.y;
            rig.c_cz[c] = cc.z;
            rig.c_ext[c] = exts[c];
            rig.c_split[c] = splits[c];
            rig.c_bias[c] = biases[c];
        }

        pass_gbuffer(&pl, &cam, spheres, boxes);
        pass_csm(&pl, &rig, spheres, boxes);
        pass_ssao_gi(&pl, &cam, kern, noise);
        pass_bilateral_dir(&pl, spat_w, 1);
        pass_bilateral_dir(&pl, spat_w, 0);
        pass_csm_composite(&pl, &cam, &rig);
    }

    printf("vrooom_ssao_bilateral_gi scale=%d width=%d height=%d frames=%d kernel=%d blur_r=%d cascades=%d csm=%dx%d\n",
           scale, IMG_W, IMG_H, frames, K_N, BLUR_R, CSM_C, CSM_S, CSM_S);
    printf("stats primary_hits=%lld csm_writes=%lld ssao_samples=%lld ssao_occluded=%lld bilateral_taps=%lld"
           " c0_px=%lld c1_px=%lld c2_px=%lld shadowed_px=%lld\n",
           (long long)pl.stats[0], (long long)pl.stats[1], (long long)pl.stats[2], (long long)pl.stats[3],
           (long long)pl.stats[4], (long long)pl.stats[5], (long long)pl.stats[6], (long long)pl.stats[7],
           (long long)pl.stats[8]);
    printf("checksum fb_fnv64=%08x%08x ao_fnv64=%08x%08x csm_fnv64=%08x%08x\n",
           (unsigned)pl.stats[9], (unsigned)pl.stats[10],
           (unsigned)pl.stats[11], (unsigned)pl.stats[12],
           (unsigned)pl.stats[13], (unsigned)pl.stats[14]);

    free(pl.g_pos);
    free(pl.g_wpos);
    free(pl.g_nrm);
    free(pl.g_wnrm);
    free(pl.g_alb);
    free(pl.g_depth);
    free(pl.csm);
    free(pl.ao_a);
    free(pl.ao_b);
    free(pl.gi_a);
    free(pl.gi_b);
    return 0;
}
