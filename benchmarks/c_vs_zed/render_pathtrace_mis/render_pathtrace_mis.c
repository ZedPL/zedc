/* Deterministic MIS Monte Carlo Path Tracer (Cornell Box + GGX + NEE + xoshiro256**). */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define IMG_W 64
#define IMG_H 64
#define MAX_BOUNCES 5
#define PI_VAL 3.14159265358979323846
#define INV_PI 0.31830988618379067154
#define INV_2P53 (1.0 / 9007199254740992.0)

/* Ceiling area light: y = 0.999, x in [-0.35, 0.35], z in [-0.35, 0.35], area = 0.49 */
#define LIGHT_Y 0.999
#define LIGHT_MIN -0.35
#define LIGHT_MAX 0.35
#define LIGHT_SPAN 0.70
#define LIGHT_AREA 0.49

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    uint64_t s0;
    uint64_t s1;
    uint64_t s2;
    uint64_t s3;
} Rng;

typedef struct {
    Vec3 albedo;
    Vec3 emission;
    double metallic;
    double roughness;
} Mat;

typedef struct {
    int hit;
    double t;
    Vec3 n;
    int mat_id;
} Hit;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static inline Vec3 v3(double x, double y, double z) {
    Vec3 v = {x, y, z};
    return v;
}
static inline Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vmul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline Vec3 vmul3(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline double vdot(Vec3 a, Vec3 b) { return (a.x * b.x + a.y * b.y) + a.z * b.z; }
static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static inline Vec3 vnorm(Vec3 a) {
    double l = sqrt(vdot(a, a));
    return l <= 1.0e-12 ? v3(0.0, 0.0, 0.0) : vmul(a, 1.0 / l);
}

static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t splitmix64_step(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline Rng rng_seed(uint64_t seed) {
    uint64_t st = seed;
    Rng r;
    r.s0 = splitmix64_step(&st);
    r.s1 = splitmix64_step(&st);
    r.s2 = splitmix64_step(&st);
    r.s3 = splitmix64_step(&st);
    return r;
}

static inline uint64_t xoshiro_u64(Rng *r) {
    uint64_t res = rotl64(r->s1 * 5ULL, 7) * 9ULL;
    uint64_t t = r->s1 << 17;
    r->s2 ^= r->s0;
    r->s3 ^= r->s1;
    r->s1 ^= r->s2;
    r->s0 ^= r->s3;
    r->s2 ^= t;
    r->s3 = rotl64(r->s3, 45);
    return res;
}

static inline double rng_f64(Rng *r) {
    uint64_t u = xoshiro_u64(r);
    return (double)(u >> 11) * INV_2P53;
}

static Mat get_mat(int id) {
    Mat m;
    m.emission = v3(0.0, 0.0, 0.0);
    m.metallic = 0.0;
    m.roughness = 1.0;
    if (id == 0) {
        /* White diffuse walls */
        m.albedo = v3(0.73, 0.73, 0.73);
    } else if (id == 1) {
        /* Red left wall */
        m.albedo = v3(0.65, 0.05, 0.05);
    } else if (id == 2) {
        /* Green right wall */
        m.albedo = v3(0.12, 0.45, 0.15);
    } else if (id == 3) {
        /* Area light */
        m.albedo = v3(0.0, 0.0, 0.0);
        m.emission = v3(16.0, 14.5, 12.0);
    } else if (id == 4) {
        /* Matte diffuse sphere */
        m.albedo = v3(0.76, 0.74, 0.68);
        m.roughness = 1.0;
    } else if (id == 5) {
        /* Glossy GGX dielectric sphere */
        m.albedo = v3(0.82, 0.56, 0.18);
        m.metallic = 0.0;
        m.roughness = 0.22;
    } else if (id == 6) {
        /* Glossy GGX metallic copper sphere */
        m.albedo = v3(0.92, 0.64, 0.48);
        m.metallic = 1.0;
        m.roughness = 0.14;
    } else {
        /* Semi-metallic teal glossy sphere */
        m.albedo = v3(0.22, 0.72, 0.76);
        m.metallic = 0.35;
        m.roughness = 0.28;
    }
    return m;
}

static void intersect_sphere(Vec3 ro, Vec3 rd, Vec3 c, double rad, int mat_id, Hit *best) {
    Vec3 oc = vsub(ro, c);
    double b = vdot(oc, rd);
    double cv = vdot(oc, oc) - rad * rad;
    double disc = b * b - cv;
    if (disc > 0.0) {
        double sq = sqrt(disc);
        double t = -b - sq;
        if (t <= 1.0e-4) {
            t = -b + sq;
        }
        if (t > 1.0e-4 && t < best->t) {
            Vec3 p = vadd(ro, vmul(rd, t));
            best->hit = 1;
            best->t = t;
            best->n = vmul(vsub(p, c), 1.0 / rad);
            best->mat_id = mat_id;
        }
    }
}

static Hit trace_scene(Vec3 ro, Vec3 rd, double t_max) {
    Hit best;
    best.hit = 0;
    best.t = t_max;
    best.n = v3(0.0, 0.0, 0.0);
    best.mat_id = -1;

    /* Ceiling area light quad: y = LIGHT_Y, x,z in [LIGHT_MIN, LIGHT_MAX] */
    if (rd.y > 1.0e-9 || rd.y < -1.0e-9) {
        double tl = (LIGHT_Y - ro.y) / rd.y;
        if (tl > 1.0e-4 && tl < best.t) {
            double lx = ro.x + rd.x * tl;
            double lz = ro.z + rd.z * tl;
            if (lx >= LIGHT_MIN && lx <= LIGHT_MAX && lz >= LIGHT_MIN && lz <= LIGHT_MAX) {
                best.hit = 1;
                best.t = tl;
                best.n = v3(0.0, -1.0, 0.0);
                best.mat_id = 3;
            }
        }
    }

    /* Cornell box walls: [-1, 1]^3 */
    if (rd.x < -1.0e-9) {
        double t = (-1.0 - ro.x) / rd.x;
        if (t > 1.0e-4 && t < best.t) {
            double y = ro.y + rd.y * t;
            double z = ro.z + rd.z * t;
            if (y >= -1.0 && y <= 1.0 && z >= -1.0 && z <= 1.0) {
                best.hit = 1;
                best.t = t;
                best.n = v3(1.0, 0.0, 0.0);
                best.mat_id = 1;
            }
        }
    } else if (rd.x > 1.0e-9) {
        double t = (1.0 - ro.x) / rd.x;
        if (t > 1.0e-4 && t < best.t) {
            double y = ro.y + rd.y * t;
            double z = ro.z + rd.z * t;
            if (y >= -1.0 && y <= 1.0 && z >= -1.0 && z <= 1.0) {
                best.hit = 1;
                best.t = t;
                best.n = v3(-1.0, 0.0, 0.0);
                best.mat_id = 2;
            }
        }
    }

    if (rd.y < -1.0e-9) {
        double t = (-1.0 - ro.y) / rd.y;
        if (t > 1.0e-4 && t < best.t) {
            double x = ro.x + rd.x * t;
            double z = ro.z + rd.z * t;
            if (x >= -1.0 && x <= 1.0 && z >= -1.0 && z <= 1.0) {
                best.hit = 1;
                best.t = t;
                best.n = v3(0.0, 1.0, 0.0);
                best.mat_id = 0;
            }
        }
    } else if (rd.y > 1.0e-9) {
        double t = (1.0 - ro.y) / rd.y;
        if (t > 1.0e-4 && t < best.t) {
            double x = ro.x + rd.x * t;
            double z = ro.z + rd.z * t;
            if (x >= -1.0 && x <= 1.0 && z >= -1.0 && z <= 1.0) {
                best.hit = 1;
                best.t = t;
                best.n = v3(0.0, -1.0, 0.0);
                best.mat_id = 0;
            }
        }
    }

    if (rd.z < -1.0e-9) {
        double t = (-1.0 - ro.z) / rd.z;
        if (t > 1.0e-4 && t < best.t) {
            double x = ro.x + rd.x * t;
            double y = ro.y + rd.y * t;
            if (x >= -1.0 && x <= 1.0 && y >= -1.0 && y <= 1.0) {
                best.hit = 1;
                best.t = t;
                best.n = v3(0.0, 0.0, 1.0);
                best.mat_id = 0;
            }
        }
    }

    /* Four spheres: 1 matte diffuse + 3 glossy GGX */
    intersect_sphere(ro, rd, v3(-0.48, -0.64, -0.32), 0.36, 4, &best);
    intersect_sphere(ro, rd, v3(0.46, -0.68, 0.24), 0.32, 5, &best);
    intersect_sphere(ro, rd, v3(0.18, -0.58, -0.44), 0.42, 6, &best);
    intersect_sphere(ro, rd, v3(-0.42, -0.76, 0.44), 0.24, 7, &best);
    return best;
}

static Vec3 onb_to_world(Vec3 n, double lx, double ly, double lz) {
    Vec3 up = (n.z < -0.999 || n.z > 0.999) ? v3(1.0, 0.0, 0.0) : v3(0.0, 0.0, 1.0);
    Vec3 t = vnorm(vcross(up, n));
    Vec3 b = vcross(n, t);
    return vadd(vadd(vmul(t, lx), vmul(b, ly)), vmul(n, lz));
}

static double mis_power(double pa, double pb) {
    double a2 = pa * pa;
    double b2 = pb * pb;
    double d = a2 + b2;
    return d <= 1.0e-20 ? 0.0 : (a2 / d);
}

static double spec_prob(Mat m) {
    if (m.roughness >= 0.95 && m.metallic <= 0.01) {
        return 0.0;
    }
    double f0m = fmax2(m.albedo.x, fmax2(m.albedo.y, m.albedo.z));
    double f0 = 0.04 * (1.0 - m.metallic) + f0m * m.metallic;
    return clamp_d(f0 + 0.25 * (1.0 - m.roughness), 0.10, 0.90);
}

static void eval_bsdf(Mat m, Vec3 n, Vec3 wo, Vec3 wi, Vec3 *fr_out, double *pdf_out) {
    double ndv = vdot(n, wo);
    double ndl = vdot(n, wi);
    if (ndv <= 1.0e-6 || ndl <= 1.0e-6) {
        *fr_out = v3(0.0, 0.0, 0.0);
        *pdf_out = 0.0;
        return;
    }
    double ps = spec_prob(m);
    Vec3 diff = vmul(m.albedo, (1.0 - m.metallic) * INV_PI);
    double pdf_diff = ndl * INV_PI;
    if (ps <= 0.0) {
        *fr_out = diff;
        *pdf_out = pdf_diff;
        return;
    }
    Vec3 h = vnorm(vadd(wo, wi));
    double ndh = fmax2(0.0, vdot(n, h));
    double vdh = fmax2(1.0e-6, vdot(wo, h));
    double a = fmax2(0.04, m.roughness * m.roughness);
    double a2 = a * a;
    double dn = ndh * ndh * (a2 - 1.0) + 1.0;
    double d_ggx = a2 / (PI_VAL * dn * dn);
    double gv = 2.0 * ndv / (ndv + sqrt(a2 + (1.0 - a2) * ndv * ndv));
    double gl = 2.0 * ndl / (ndl + sqrt(a2 + (1.0 - a2) * ndl * ndl));
    double om = 1.0 - vdh;
    double om2 = om * om;
    double om5 = om2 * om2 * om;
    Vec3 f0 = vadd(vmul(v3(0.04, 0.04, 0.04), 1.0 - m.metallic), vmul(m.albedo, m.metallic));
    Vec3 fres = v3(
        f0.x + (1.0 - f0.x) * om5,
        f0.y + (1.0 - f0.y) * om5,
        f0.z + (1.0 - f0.z) * om5
    );
    double denom = 4.0 * ndv * ndl;
    Vec3 spec = vmul(fres, (d_ggx * gv * gl) / denom);
    double pdf_spec = (d_ggx * ndh) / (4.0 * vdh);
    *fr_out = vadd(diff, spec);
    *pdf_out = (1.0 - ps) * pdf_diff + ps * pdf_spec;
}

static void sample_disk(Rng *rng, double *ox, double *oy, double *or2) {
    for (int k = 0; k < 16; k++) {
        double dx = 2.0 * rng_f64(rng) - 1.0;
        double dy = 2.0 * rng_f64(rng) - 1.0;
        double r2 = dx * dx + dy * dy;
        if (r2 > 1.0e-12 && r2 <= 1.0) {
            *ox = dx;
            *oy = dy;
            *or2 = r2;
            return;
        }
    }
    *ox = 0.5;
    *oy = 0.0;
    *or2 = 0.25;
}

static Vec3 sample_bsdf_dir(Mat m, Vec3 n, Vec3 wo, Rng *rng) {
    double ps = spec_prob(m);
    double u_lobe = rng_f64(rng);
    double dx = 0.0, dy = 0.0, r2 = 0.25;
    sample_disk(rng, &dx, &dy, &r2);
    if (u_lobe < ps) {
        double u_th = rng_f64(rng);
        double a = fmax2(0.04, m.roughness * m.roughness);
        double a2 = a * a;
        double ct2 = (1.0 - u_th) / (1.0 + (a2 - 1.0) * u_th);
        double ct = sqrt(fmax2(0.0, ct2));
        double st = sqrt(fmax2(0.0, 1.0 - ct2));
        double inv_r = 1.0 / sqrt(r2);
        Vec3 h = onb_to_world(n, st * dx * inv_r, st * dy * inv_r, ct);
        double woh = vdot(wo, h);
        return vnorm(vsub(vmul(h, 2.0 * woh), wo));
    }
    return onb_to_world(n, dx, dy, sqrt(fmax2(0.0, 1.0 - r2)));
}

static uint64_t fnv_byte(uint64_t h, uint64_t b) {
    return (h ^ (b & 255ULL)) * 1099511628211ULL;
}

static uint64_t to_u8(double v) {
    double c = clamp_d(v, 0.0, 1.0e6);
    double tm = c / (1.0 + c);
    int64_t iv = (int64_t)(sqrt(tm) * 255.0 + 0.5);
    if (iv < 0) {
        return 0;
    }
    if (iv > 255) {
        return 255;
    }
    return (uint64_t)iv;
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) {
        return 1;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 100000) {
            return 1;
        }
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int spp = 12 * scale;
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    double inv_s = 1.0 / (double)spp;
    Vec3 cam_o = v3(0.0, 0.0, 2.75);
    Vec3 light_le = v3(16.0, 14.5, 12.0);

    int64_t total_bounces = 0;
    int64_t shadow_rays = 0;
    int64_t rr_kills = 0;
    Vec3 sum_rgb = v3(0.0, 0.0, 0.0);
    uint64_t cksum = 14695981039346656037ULL;

    for (int py = 0; py < IMG_H; py++) {
        for (int px = 0; px < IMG_W; px++) {
            int idx = py * IMG_W + px;
            Rng rng = rng_seed((uint64_t)(idx + 1) * 0x9e3779b97f4a7c15ULL);
            Vec3 p_acc = v3(0.0, 0.0, 0.0);

            for (int s = 0; s < spp; s++) {
                double jx = rng_f64(&rng);
                double jy = rng_f64(&rng);
                Vec3 ro = cam_o;
                Vec3 rd = vnorm(v3(
                    2.0 * ((double)px + jx) * inv_w - 1.0,
                    1.0 - 2.0 * ((double)py + jy) * inv_h,
                    -1.85
                ));
                Vec3 thru = v3(1.0, 1.0, 1.0);
                Vec3 col = v3(0.0, 0.0, 0.0);
                double prev_pdf = 0.0;

                for (int b = 0; b < MAX_BOUNCES; b++) {
                    Hit hit = trace_scene(ro, rd, 1.0e20);
                    if (!hit.hit) {
                        break;
                    }
                    total_bounces += 1;
                    Mat mat = get_mat(hit.mat_id);

                    /* Direct hit on area light */
                    if (hit.mat_id == 3) {
                        double cos_l = -rd.y;
                        if (cos_l > 1.0e-6) {
                            double w = 1.0;
                            if (b > 0) {
                                double pdf_l = (hit.t * hit.t) / (LIGHT_AREA * cos_l);
                                w = mis_power(prev_pdf, pdf_l);
                            }
                            col = vadd(col, vmul(vmul3(thru, mat.emission), w));
                        }
                        break;
                    }

                    Vec3 pos = vadd(ro, vmul(rd, hit.t));
                    Vec3 n = vdot(hit.n, rd) < 0.0 ? hit.n : vmul(hit.n, -1.0);
                    Vec3 wo = vmul(rd, -1.0);
                    Vec3 p_off = vadd(pos, vmul(n, 1.0e-4));

                    /* Next-Event Estimation (area light sampling + Veach MIS) */
                    double lu1 = rng_f64(&rng);
                    double lu2 = rng_f64(&rng);
                    Vec3 lp = v3(LIGHT_MIN + LIGHT_SPAN * lu1, LIGHT_Y, LIGHT_MIN + LIGHT_SPAN * lu2);
                    Vec3 to_l = vsub(lp, p_off);
                    double dist2 = vdot(to_l, to_l);
                    double dist = sqrt(dist2);
                    Vec3 lwi = vmul(to_l, 1.0 / dist);
                    double ndl_nee = vdot(n, lwi);
                    double cos_l_nee = lwi.y;
                    if (ndl_nee > 1.0e-6 && cos_l_nee > 1.0e-6) {
                        shadow_rays += 1;
                        Hit sh = trace_scene(p_off, lwi, dist - 1.0e-3);
                        if (!sh.hit) {
                            double pdf_l = dist2 / (LIGHT_AREA * cos_l_nee);
                            Vec3 fr_nee;
                            double pdf_b_nee = 0.0;
                            eval_bsdf(mat, n, wo, lwi, &fr_nee, &pdf_b_nee);
                            if (pdf_b_nee > 1.0e-9) {
                                double w_nee = mis_power(pdf_l, pdf_b_nee);
                                Vec3 contrib = vmul(
                                    vmul3(vmul3(thru, light_le), fr_nee),
                                    (ndl_nee * w_nee) / pdf_l
                                );
                                col = vadd(col, contrib);
                            }
                        }
                    }

                    /* BSDF Importance Sampling for next bounce */
                    Vec3 wi = sample_bsdf_dir(mat, n, wo, &rng);
                    double ndl = vdot(n, wi);
                    if (ndl <= 1.0e-6) {
                        break;
                    }
                    Vec3 fr;
                    double pdf_b = 0.0;
                    eval_bsdf(mat, n, wo, wi, &fr, &pdf_b);
                    if (pdf_b <= 1.0e-9) {
                        break;
                    }
                    thru = vmul(vmul3(thru, fr), ndl / pdf_b);
                    prev_pdf = pdf_b;

                    /* Russian Roulette */
                    if (b >= 2) {
                        double p_rr = clamp_d(fmax2(thru.x, fmax2(thru.y, thru.z)), 0.05, 0.95);
                        if (rng_f64(&rng) > p_rr) {
                            rr_kills += 1;
                            break;
                        }
                        thru = vmul(thru, 1.0 / p_rr);
                    }
                    ro = p_off;
                    rd = wi;
                }
                p_acc = vadd(p_acc, col);
            }

            Vec3 pcol = vmul(p_acc, inv_s);
            sum_rgb = vadd(sum_rgb, pcol);
            cksum = fnv_byte(fnv_byte(fnv_byte(cksum, to_u8(pcol.x)), to_u8(pcol.y)), to_u8(pcol.z));
        }
    }

    double inv_pix = 1.0 / (double)(IMG_W * IMG_H);
    double mr = sum_rgb.x * inv_pix;
    double mg = sum_rgb.y * inv_pix;
    double mb = sum_rgb.z * inv_pix;
    double lum = (0.2126 * mr + 0.7152 * mg) + 0.0722 * mb;
    int64_t r_e6 = (int64_t)(mr * 1.0e6 + 0.5);
    int64_t g_e6 = (int64_t)(mg * 1.0e6 + 0.5);
    int64_t b_e6 = (int64_t)(mb * 1.0e6 + 0.5);
    int64_t lum_e6 = (int64_t)(lum * 1.0e6 + 0.5);
    cksum = fnv_byte(cksum, (uint64_t)(total_bounces & 255));
    cksum = fnv_byte(cksum, (uint64_t)(shadow_rays & 255));

    printf(
        "render_pathtrace_mis scale=%d res=%dx%d spp=%d bounces=%lld shadow_rays=%lld "
        "rr_kills=%lld r_e6=%lld g_e6=%lld b_e6=%lld lum_e6=%lld checksum=%016llx\n",
        scale,
        IMG_W,
        IMG_H,
        spp,
        (long long)total_bounces,
        (long long)shadow_rays,
        (long long)rr_kills,
        (long long)r_e6,
        (long long)g_e6,
        (long long)b_e6,
        (long long)lum_e6,
        (unsigned long long)cksum
    );
    return 0;
}
