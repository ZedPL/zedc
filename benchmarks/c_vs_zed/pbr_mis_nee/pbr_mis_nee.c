/* Deterministic Physically-Based Monte Carlo Path Tracer with MIS, NEE, and Russian Roulette.
 * C99 reference implementation matching benchmarks/c_vs_zed/pbr_mis_nee/pbr_mis_nee.zed bit-for-bit.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define PI_VAL 3.14159265358979323846
#define INV_PI 0.31830988618379067154
#define IMG_W 48
#define IMG_H 48
#define MAX_BOUNCES 8
#define LIGHT_E 0.38
#define LIGHT_Y 1.995
#define LIGHT_AREA 0.5776
#define MAX_PRIMS 40

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    uint32_t hi, lo, inc;
} Rng;

typedef struct {
    Vec3 geo[MAX_PRIMS * 3];
    int meta[MAX_PRIMS * 2];
    Vec3 b0_min, b0_max;
    Vec3 b1_min, b1_max;
    int n_prims;
} Scene;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}
static inline Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static inline Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static inline Vec3 vmul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static inline Vec3 vmul3(Vec3 a, Vec3 b) { return v3(a.x * b.x, a.y * b.y, a.z * b.z); }
static inline double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static inline Vec3 vmin3(Vec3 a, Vec3 b) {
    return v3(fmin2(a.x, b.x), fmin2(a.y, b.y), fmin2(a.z, b.z));
}
static inline Vec3 vmax3(Vec3 a, Vec3 b) {
    return v3(fmax2(a.x, b.x), fmax2(a.y, b.y), fmax2(a.z, b.z));
}
static inline Vec3 vnorm(Vec3 a) {
    double l = sqrt(vdot(a, a));
    return l <= 1.0e-12 ? v3(0.0, 0.0, 0.0) : vmul(a, 1.0 / l);
}

static inline double sinv(double d) {
    if (d > -1.0e-12 && d < 1.0e-12) return d < 0.0 ? -1.0e12 : 1.0e12;
    return 1.0 / d;
}

static inline Vec3 onb_dir(Vec3 n, double sx, double sy, double sz) {
    Vec3 up = (n.x > 0.1 || n.x < -0.1) ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 u = vnorm(vcross(up, n));
    Vec3 v = vcross(n, u);
    return vadd(vadd(vmul(u, sx), vmul(v, sy)), vmul(n, sz));
}

static inline Vec3 fresnel(Vec3 f0, double om) {
    double f5 = om * om * (om * om) * om;
    return v3(f0.x + (1.0 - f0.x) * f5, f0.y + (1.0 - f0.y) * f5, f0.z + (1.0 - f0.z) * f5);
}

static inline double g1_ggx(double nd, double a2) {
    return 2.0 * nd / (nd + sqrt(a2 + (1.0 - a2) * nd * nd));
}

static void mat_props(int id, Vec3 *alb, Vec3 *em, double *met, double *rgh) {
    *em = v3(0.0, 0.0, 0.0);
    if (id == 1) {
        *alb = v3(0.65, 0.08, 0.08);
        *met = 0.0;
        *rgh = 0.90;
    } else if (id == 2) {
        *alb = v3(0.12, 0.45, 0.15);
        *met = 0.0;
        *rgh = 0.90;
    } else if (id == 3) {
        *alb = v3(0.0, 0.0, 0.0);
        *em = v3(18.0, 16.0, 13.0);
        *met = 0.0;
        *rgh = 1.0;
    } else if (id == 4) {
        *alb = v3(0.78, 0.75, 0.68);
        *met = 0.05;
        *rgh = 0.35;
    } else if (id == 5) {
        *alb = v3(0.95, 0.76, 0.34);
        *met = 0.92;
        *rgh = 0.22;
    } else if (id == 6) {
        *alb = v3(0.18, 0.42, 0.86);
        *met = 0.06;
        *rgh = 0.16;
    } else {
        *alb = v3(0.73, 0.73, 0.73);
        *met = 0.0;
        *rgh = 0.90;
    }
}

static double pcg_draw(Rng *r) {
    uint64_t a = ((uint64_t)r->lo ^ (((uint64_t)r->lo >> 18) | (((uint64_t)r->hi & 262143ULL) << 14))) >> 27;
    uint64_t xs = a | ((((uint64_t)r->hi ^ ((uint64_t)r->hi >> 18)) & 134217727ULL) << 5);
    uint64_t rot = (uint64_t)r->hi >> 27;
    uint64_t lrot = (32ULL - rot) & 31ULL;
    uint64_t u32 = (xs >> rot) | ((xs & (4294967295ULL >> lrot)) << lrot);
    uint64_t p0 = (uint64_t)r->lo * 32557ULL + (uint64_t)r->inc;
    uint64_t mid = (p0 >> 16) + (uint64_t)r->lo * 19605ULL;
    uint64_t q0 = (uint64_t)r->lo * 62509ULL + (uint64_t)r->hi * 32557ULL + (mid >> 16);
    uint64_t q1 = ((uint64_t)r->lo & 65535ULL) * 22609ULL + ((uint64_t)r->hi & 65535ULL) * 19605ULL;
    r->hi = (uint32_t)((q0 + ((q1 & 65535ULL) << 16)) & 4294967295ULL);
    r->lo = (uint32_t)((p0 & 65535ULL) + ((mid & 65535ULL) << 16));
    return (double)u32 * (1.0 / 4294967296.0);
}

static void sample_disk(Rng *rng, double *ox, double *oy) {
    double rx = 0.0, ry = 0.0;
    for (int i = 0; i < 64; i++) {
        double u0 = pcg_draw(rng);
        double u1 = pcg_draw(rng);
        double dx = 2.0 * u0 - 1.0;
        double dy = 2.0 * u1 - 1.0;
        double r2 = dx * dx + dy * dy;
        if (r2 > 1.0e-12 && r2 < 1.0) {
            rx = dx;
            ry = dy;
            break;
        }
    }
    *ox = rx;
    *oy = ry;
}

static void push_tri(Scene *sc, Vec3 a, Vec3 b, Vec3 c, int mat) {
    int p = sc->n_prims;
    sc->geo[p * 3] = a;
    sc->geo[p * 3 + 1] = vsub(b, a);
    sc->geo[p * 3 + 2] = vsub(c, a);
    sc->meta[p * 2] = 0;
    sc->meta[p * 2 + 1] = mat;
    sc->n_prims = p + 1;
}

static void push_quad(Scene *sc, Vec3 a, Vec3 b, Vec3 c, Vec3 d, int mat) {
    push_tri(sc, a, b, c, mat);
    push_tri(sc, a, c, d, mat);
}

static void push_sph(Scene *sc, Vec3 c, double rad, int mat) {
    int p = sc->n_prims;
    sc->geo[p * 3] = c;
    sc->geo[p * 3 + 1] = v3(rad, 0.0, 0.0);
    sc->geo[p * 3 + 2] = v3(0.0, 0.0, 0.0);
    sc->meta[p * 2] = 1;
    sc->meta[p * 2 + 1] = mat;
    sc->n_prims = p + 1;
}

static Vec3 box_pt(Vec3 cen, Vec3 ext, double ca, double sa, double sx, double sy, double sz) {
    double lx = ext.x * sx;
    double lz = ext.z * sz;
    return v3(cen.x + lx * ca - lz * sa, cen.y + ext.y * sy, cen.z + lx * sa + lz * ca);
}

static void push_rot_box(Scene *sc, Vec3 cen, Vec3 ext, double ca, double sa, int mat,
                         Vec3 *out_mn, Vec3 *out_mx) {
    Vec3 c0 = box_pt(cen, ext, ca, sa, -1.0, -1.0, -1.0);
    Vec3 c1 = box_pt(cen, ext, ca, sa, 1.0, -1.0, -1.0);
    Vec3 c2 = box_pt(cen, ext, ca, sa, 1.0, -1.0, 1.0);
    Vec3 c3 = box_pt(cen, ext, ca, sa, -1.0, -1.0, 1.0);
    Vec3 c4 = box_pt(cen, ext, ca, sa, -1.0, 1.0, -1.0);
    Vec3 c5 = box_pt(cen, ext, ca, sa, 1.0, 1.0, -1.0);
    Vec3 c6 = box_pt(cen, ext, ca, sa, 1.0, 1.0, 1.0);
    Vec3 c7 = box_pt(cen, ext, ca, sa, -1.0, 1.0, 1.0);
    push_quad(sc, c0, c3, c2, c1, mat);
    push_quad(sc, c4, c5, c6, c7, mat);
    push_quad(sc, c0, c1, c5, c4, mat);
    push_quad(sc, c2, c3, c7, c6, mat);
    push_quad(sc, c3, c0, c4, c7, mat);
    push_quad(sc, c1, c2, c6, c5, mat);
    Vec3 mn = vmin3(vmin3(vmin3(c0, c1), vmin3(c2, c3)), vmin3(vmin3(c4, c5), vmin3(c6, c7)));
    Vec3 mx = vmax3(vmax3(vmax3(c0, c1), vmax3(c2, c3)), vmax3(vmax3(c4, c5), vmax3(c6, c7)));
    *out_mn = vsub(mn, v3(1.0e-4, 1.0e-4, 1.0e-4));
    *out_mx = vadd(mx, v3(1.0e-4, 1.0e-4, 1.0e-4));
}

static void build_scene(Scene *sc) {
    sc->n_prims = 0;
    push_quad(sc, v3(-1.0, 0.0, -1.0), v3(1.0, 0.0, -1.0), v3(1.0, 0.0, 1.0), v3(-1.0, 0.0, 1.0), 0);
    push_quad(sc, v3(-1.0, 2.0, 1.0), v3(1.0, 2.0, 1.0), v3(1.0, 2.0, -1.0), v3(-1.0, 2.0, -1.0), 0);
    push_quad(sc, v3(-1.0, 0.0, -1.0), v3(-1.0, 2.0, -1.0), v3(1.0, 2.0, -1.0), v3(1.0, 0.0, -1.0), 0);
    push_quad(sc, v3(-1.0, 0.0, 1.0), v3(-1.0, 2.0, 1.0), v3(-1.0, 2.0, -1.0), v3(-1.0, 0.0, -1.0), 1);
    push_quad(sc, v3(1.0, 0.0, -1.0), v3(1.0, 2.0, -1.0), v3(1.0, 2.0, 1.0), v3(1.0, 0.0, 1.0), 2);
    push_quad(sc, v3(-LIGHT_E, LIGHT_Y, -LIGHT_E), v3(LIGHT_E, LIGHT_Y, -LIGHT_E),
              v3(LIGHT_E, LIGHT_Y, LIGHT_E), v3(-LIGHT_E, LIGHT_Y, LIGHT_E), 3);
    push_rot_box(sc, v3(-0.34, 0.60, -0.30), v3(0.28, 0.60, 0.28), 0.96, 0.28, 4,
                 &sc->b0_min, &sc->b0_max);
    push_rot_box(sc, v3(0.36, 0.30, 0.22), v3(0.28, 0.30, 0.28),
                 12.0 / 13.0, -5.0 / 13.0, 0, &sc->b1_min, &sc->b1_max);
    push_sph(sc, v3(0.36, 0.84, 0.22), 0.24, 5);
    push_sph(sc, v3(-0.42, 0.26, 0.38), 0.26, 6);
}

static int hit_aabb(Vec3 mn, Vec3 mx, Vec3 ro, Vec3 inv_d, double t_max) {
    double tx0 = (mn.x - ro.x) * inv_d.x;
    double tx1 = (mx.x - ro.x) * inv_d.x;
    double tmin = fmax2(1.0e-5, fmin2(tx0, tx1));
    double tmax = fmin2(t_max, fmax2(tx0, tx1));
    double ty0 = (mn.y - ro.y) * inv_d.y;
    double ty1 = (mx.y - ro.y) * inv_d.y;
    tmin = fmax2(tmin, fmin2(ty0, ty1));
    tmax = fmin2(tmax, fmax2(ty0, ty1));
    double tz0 = (mn.z - ro.z) * inv_d.z;
    double tz1 = (mx.z - ro.z) * inv_d.z;
    tmin = fmax2(tmin, fmin2(tz0, tz1));
    tmax = fmin2(tmax, fmax2(tz0, tz1));
    return tmax >= tmin;
}

static double hit_prim(const Scene *sc, int p, Vec3 ro, Vec3 rd, double t_max) {
    int po = p * 3;
    if (sc->meta[p * 2] == 0) {
        Vec3 v0 = sc->geo[po];
        Vec3 e1 = sc->geo[po + 1];
        Vec3 e2 = sc->geo[po + 2];
        Vec3 pv = vcross(rd, e2);
        double det = vdot(e1, pv);
        if (det > -1.0e-12 && det < 1.0e-12) return -1.0;
        double idet = 1.0 / det;
        Vec3 tv = vsub(ro, v0);
        double u = vdot(tv, pv) * idet;
        if (u < 0.0 || u > 1.0) return -1.0;
        Vec3 qv = vcross(tv, e1);
        double v = vdot(rd, qv) * idet;
        if (v < 0.0 || u + v > 1.0) return -1.0;
        double t = vdot(e2, qv) * idet;
        return (t > 1.0e-5 && t < t_max) ? t : -1.0;
    }
    Vec3 oc = vsub(ro, sc->geo[po]);
    double rad = sc->geo[po + 1].x;
    double b = vdot(oc, rd);
    double disc = b * b - (vdot(oc, oc) - rad * rad);
    if (disc < 0.0) return -1.0;
    double s = sqrt(disc);
    double t0 = -b - s;
    if (t0 > 1.0e-5 && t0 < t_max) return t0;
    double t1 = -b + s;
    return (t1 > 1.0e-5 && t1 < t_max) ? t1 : -1.0;
}

static void trace_range(const Scene *sc, int lo, int hi, Vec3 ro, Vec3 rd,
                        int *hp, double *ht, int *pt) {
    int bp = *hp;
    double bt = *ht;
    for (int p = lo; p < hi; p++) {
        double t = hit_prim(sc, p, ro, rd, bt);
        if (t > 0.0 && t < bt) {
            bt = t;
            bp = p;
        }
    }
    *hp = bp;
    *ht = bt;
    *pt += (hi - lo);
}

static void trace_ray(const Scene *sc, Vec3 ro, Vec3 rd,
                      int *out_hp, double *out_ht, Vec3 *out_hn, int *out_pt) {
    Vec3 inv_d = v3(sinv(rd.x), sinv(rd.y), sinv(rd.z));
    int hp = -1;
    double ht = 1.0e30;
    int pt = 0;
    trace_range(sc, 0, 12, ro, rd, &hp, &ht, &pt);
    if (hit_aabb(sc->b0_min, sc->b0_max, ro, inv_d, ht))
        trace_range(sc, 12, 24, ro, rd, &hp, &ht, &pt);
    if (hit_aabb(sc->b1_min, sc->b1_max, ro, inv_d, ht))
        trace_range(sc, 24, 36, ro, rd, &hp, &ht, &pt);
    trace_range(sc, 36, sc->n_prims, ro, rd, &hp, &ht, &pt);
    Vec3 hn = v3(0.0, 0.0, 0.0);
    if (hp >= 0) {
        int po = hp * 3;
        Vec3 n0 = (sc->meta[hp * 2] == 0)
            ? vnorm(vcross(sc->geo[po + 1], sc->geo[po + 2]))
            : vnorm(vsub(vadd(ro, vmul(rd, ht)), sc->geo[po]));
        hn = vdot(n0, rd) > 0.0 ? vmul(n0, -1.0) : n0;
    }
    *out_hp = hp;
    *out_ht = ht;
    *out_hn = hn;
    *out_pt = pt;
}

static int shadow_range(const Scene *sc, int lo, int hi, Vec3 ro, Vec3 rd, double t_max, int *pt) {
    for (int p = lo; p < hi; p++) {
        *pt += 1;
        if (hit_prim(sc, p, ro, rd, t_max) > 0.0) return 1;
    }
    return 0;
}

static int trace_shadow(const Scene *sc, Vec3 ro, Vec3 rd, double t_max, int *out_pt) {
    Vec3 inv_d = v3(sinv(rd.x), sinv(rd.y), sinv(rd.z));
    int pt = 0;
    if (shadow_range(sc, 36, sc->n_prims, ro, rd, t_max, &pt)) {
        *out_pt = pt;
        return 1;
    }
    if (hit_aabb(sc->b0_min, sc->b0_max, ro, inv_d, t_max) &&
        shadow_range(sc, 12, 24, ro, rd, t_max, &pt)) {
        *out_pt = pt;
        return 1;
    }
    if (hit_aabb(sc->b1_min, sc->b1_max, ro, inv_d, t_max) &&
        shadow_range(sc, 24, 36, ro, rd, t_max, &pt)) {
        *out_pt = pt;
        return 1;
    }
    if (shadow_range(sc, 0, 10, ro, rd, t_max, &pt)) {
        *out_pt = pt;
        return 1;
    }
    *out_pt = pt;
    return 0;
}

static void eval_bsdf(Vec3 n, Vec3 wo, Vec3 wi, Vec3 alb, double met, double rgh,
                      Vec3 *out_f, double *out_pdf) {
    double ndotv = vdot(n, wo);
    double ndotl = vdot(n, wi);
    if (ndotv <= 1.0e-6 || ndotl <= 1.0e-6) {
        *out_f = v3(0.0, 0.0, 0.0);
        *out_pdf = 0.0;
        return;
    }
    double a = fmax2(rgh * rgh, 0.04);
    double a2 = a * a;
    Vec3 f0 = v3(0.04 + (alb.x - 0.04) * met, 0.04 + (alb.y - 0.04) * met,
                 0.04 + (alb.z - 0.04) * met);
    Vec3 fv = fresnel(f0, 1.0 - clamp_d(ndotv, 0.0, 1.0));
    double sp = clamp_d(0.5 * (met + 0.2126 * fv.x + 0.7152 * fv.y + 0.0722 * fv.z), 0.12, 0.92);
    Vec3 hv = vnorm(vadd(wo, wi));
    double ndoth = fmax2(vdot(n, hv), 1.0e-6);
    double vdoth = fmax2(vdot(wo, hv), 1.0e-6);
    double denom = ndoth * ndoth * (a2 - 1.0) + 1.0;
    double d_ggx = a2 / (PI_VAL * denom * denom);
    double g_ggx = g1_ggx(ndotv, a2) * g1_ggx(ndotl, a2);
    Vec3 fh = fresnel(f0, 1.0 - clamp_d(vdoth, 0.0, 1.0));
    Vec3 f_spec = vmul(fh, d_ggx * g_ggx / (4.0 * ndotv * ndotl));
    Vec3 kd = v3((1.0 - fh.x) * (1.0 - met), (1.0 - fh.y) * (1.0 - met), (1.0 - fh.z) * (1.0 - met));
    Vec3 f_diff = vmul(vmul3(kd, alb), INV_PI);
    *out_f = vadd(f_diff, f_spec);
    double pdf_spec = d_ggx * ndoth / (4.0 * vdoth);
    double pdf_diff = ndotl * INV_PI;
    *out_pdf = sp * pdf_spec + (1.0 - sp) * pdf_diff;
}

static int sample_bsdf(Vec3 n, Vec3 wo, Vec3 alb, double met, double rgh, Rng *rng,
                       Vec3 *out_wi, Vec3 *out_f, double *out_pdf) {
    double ndotv = fmax2(vdot(n, wo), 1.0e-5);
    double a = fmax2(rgh * rgh, 0.04);
    double a2 = a * a;
    Vec3 f0 = v3(0.04 + (alb.x - 0.04) * met, 0.04 + (alb.y - 0.04) * met,
                 0.04 + (alb.z - 0.04) * met);
    Vec3 fv = fresnel(f0, 1.0 - clamp_d(ndotv, 0.0, 1.0));
    double sp = clamp_d(0.5 * (met + 0.2126 * fv.x + 0.7152 * fv.y + 0.0722 * fv.z), 0.12, 0.92);
    double u_lobe = pcg_draw(rng);
    Vec3 wi;
    if (u_lobe < sp) {
        double u1 = pcg_draw(rng);
        double cos_th = sqrt((1.0 - u1) / (1.0 + (a2 - 1.0) * u1));
        double sin_th = sqrt(fmax2(0.0, 1.0 - cos_th * cos_th));
        double dx, dy;
        sample_disk(rng, &dx, &dy);
        double dr = sqrt(dx * dx + dy * dy);
        double cp = dr > 1.0e-12 ? dx / dr : 1.0;
        double sp_a = dr > 1.0e-12 ? dy / dr : 0.0;
        Vec3 hv = onb_dir(n, sin_th * cp, sin_th * sp_a, cos_th);
        double vdoth = vdot(wo, hv);
        if (vdoth <= 1.0e-6) return 0;
        wi = vnorm(vsub(vmul(hv, 2.0 * vdoth), wo));
    } else {
        double dx, dy;
        sample_disk(rng, &dx, &dy);
        wi = onb_dir(n, dx, dy, sqrt(fmax2(0.0, 1.0 - dx * dx - dy * dy)));
    }
    if (vdot(n, wi) <= 1.0e-6) return 0;
    eval_bsdf(n, wo, wi, alb, met, rgh, out_f, out_pdf);
    if (*out_pdf <= 1.0e-12) return 0;
    *out_wi = wi;
    return 1;
}

static double mis_w2(double p_a, double p_b) {
    double a2 = p_a * p_a;
    double b2 = p_b * p_b;
    return a2 / (a2 + b2);
}

typedef struct {
    int64_t rays, nee_rays, nee_vis, bsdf_lhits, prim_tests, rr_terms;
} Counters;

static Vec3 trace_path(const Scene *sc, Vec3 ro, Vec3 rd, Rng *rng, Counters *cnt) {
    Vec3 tp = v3(1.0, 1.0, 1.0);
    Vec3 rad = v3(0.0, 0.0, 0.0);
    Vec3 le = v3(18.0, 16.0, 13.0);
    double prev_pdf = 0.0;
    for (int b = 0; b < MAX_BOUNCES; b++) {
        int hp_id, pt;
        double ht;
        Vec3 hn;
        trace_ray(sc, ro, rd, &hp_id, &ht, &hn, &pt);
        cnt->rays += 1;
        cnt->prim_tests += pt;
        if (hp_id < 0) break;
        int mid = sc->meta[hp_id * 2 + 1];
        Vec3 alb, em;
        double met, rgh;
        mat_props(mid, &alb, &em, &met, &rgh);
        if (mid == 3) {
            if (b == 0) {
                rad = vadd(rad, vmul3(tp, em));
            } else {
                double cos_l = rd.y;
                if (cos_l > 1.0e-6) {
                    double pdf_l = (ht * ht) / (LIGHT_AREA * cos_l);
                    double wb = mis_w2(prev_pdf, pdf_l);
                    rad = vadd(rad, vmul(vmul3(tp, em), wb));
                    cnt->bsdf_lhits += 1;
                }
            }
            break;
        }
        Vec3 hit_p = vadd(ro, vmul(rd, ht));
        Vec3 wo = vmul(rd, -1.0);
        Vec3 ori = vadd(hit_p, vmul(hn, 1.0e-4));
        double u0 = pcg_draw(rng);
        double u1 = pcg_draw(rng);
        Vec3 lp = v3(-LIGHT_E + 2.0 * LIGHT_E * u0, LIGHT_Y, -LIGHT_E + 2.0 * LIGHT_E * u1);
        Vec3 to_l = vsub(lp, ori);
        double dist2 = vdot(to_l, to_l);
        double dist = sqrt(dist2);
        Vec3 l_dir = vmul(to_l, 1.0 / dist);
        double ndotl = vdot(hn, l_dir);
        double cos_l = l_dir.y;
        if (ndotl > 1.0e-6 && cos_l > 1.0e-6) {
            int spt = 0;
            cnt->nee_rays += 1;
            int occ = trace_shadow(sc, ori, l_dir, dist - 1.0e-3, &spt);
            cnt->prim_tests += spt;
            if (!occ) {
                cnt->nee_vis += 1;
                double pdf_l = dist2 / (LIGHT_AREA * cos_l);
                Vec3 f_nee;
                double pdf_b;
                eval_bsdf(hn, wo, l_dir, alb, met, rgh, &f_nee, &pdf_b);
                if (pdf_b > 1.0e-12) {
                    double wn = mis_w2(pdf_l, pdf_b);
                    rad = vadd(rad, vmul(vmul3(vmul3(tp, le), f_nee), ndotl * wn / pdf_l));
                }
            }
        }
        Vec3 wi, f_s;
        double pdf_s;
        if (!sample_bsdf(hn, wo, alb, met, rgh, rng, &wi, &f_s, &pdf_s)) break;
        tp = vmul3(tp, vmul(f_s, vdot(hn, wi) / pdf_s));
        prev_pdf = pdf_s;
        if (b >= 2) {
            double p_surv = clamp_d(fmax2(tp.x, fmax2(tp.y, tp.z)), 0.05, 0.95);
            if (pcg_draw(rng) >= p_surv) {
                cnt->rr_terms += 1;
                break;
            }
            tp = vmul(tp, 1.0 / p_surv);
        }
        ro = ori;
        rd = wi;
    }
    return rad;
}

static int to_u8(double v) {
    double x = fmax2(v, 0.0);
    double t = (x * (2.51 * x + 0.03)) / (x * (2.43 * x + 0.59) + 0.14);
    double g = sqrt(clamp_d(t, 0.0, 1.0));
    int q = (int)(g * 255.0 + 0.5);
    return q < 0 ? 0 : (q > 255 ? 255 : q);
}

static void fnv_b(uint32_t *hi, uint32_t *lo, int b) {
    uint64_t xlo = (uint64_t)(*lo) ^ (uint64_t)(b & 255);
    uint64_t nlo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(*hi) * 435ULL + xlo * 256ULL + (nlo >> 32)) & 4294967295ULL;
    *hi = (uint32_t)nhi;
    *lo = (uint32_t)(nlo & 4294967295ULL);
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    int64_t acc = 0;
    if (s[0] == '\0') return 1;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int spp = scale * 4;
    Scene sc;
    build_scene(&sc);
    Vec3 cam_o = v3(0.0, 0.98, 2.75);
    Vec3 cw = vnorm(vsub(v3(0.0, 0.92, 0.0), cam_o));
    Vec3 cu = vnorm(vcross(cw, v3(0.0, 1.0, 0.0)));
    Vec3 cv = vcross(cu, cw);
    double inv_spp = 1.0 / (double)spp;
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    Counters cnt = {0, 0, 0, 0, 0, 0};
    double lum = 0.0;
    uint32_t h_hi = 3421674724U, h_lo = 2216829733U;
    for (int pix = 0; pix < IMG_W * IMG_H; pix++) {
        int px = pix % IMG_W;
        int py = pix / IMG_W;
        uint32_t inc = (uint32_t)(((pix * 2 + 1) & 2147483647));
        Rng rng = {0U, 0U, inc};
        (void)pcg_draw(&rng);
        uint64_t slo = (uint64_t)rng.lo + (((uint64_t)pix * 747796405ULL + 2891336453ULL) & 4294967295ULL);
        rng.hi = (uint32_t)((rng.hi + (slo >> 32)) & 4294967295ULL);
        rng.lo = (uint32_t)(slo & 4294967295ULL);
        (void)pcg_draw(&rng);
        double sh0 = pcg_draw(&rng);
        double sh1 = pcg_draw(&rng);
        Vec3 acc = v3(0.0, 0.0, 0.0);
        for (int s = 0; s < spp; s++) {
            int x = s & 65535;
            int r0 = 0, r1 = 0, v = 32768;
            for (int i = 0; i < 16; i++) {
                int b0 = x & 1;
                if (b0 != 0) r1 ^= v;
                r0 = (r0 << 1) | b0;
                x >>= 1;
                v ^= (v >> 1);
            }
            double j0 = (double)r0 * (1.0 / 65536.0) + sh0;
            double j1 = (double)r1 * (1.0 / 65536.0) + sh1;
            double u = 2.0 * (((double)px + (j0 >= 1.0 ? j0 - 1.0 : j0)) * inv_w) - 1.0;
            double vv = 1.0 - 2.0 * (((double)py + (j1 >= 1.0 ? j1 - 1.0 : j1)) * inv_h);
            Vec3 rd = vnorm(vadd(vadd(vmul(cu, u), vmul(cv, vv)), vmul(cw, 1.65)));
            acc = vadd(acc, trace_path(&sc, cam_o, rd, &rng, &cnt));
        }
        int r8 = to_u8(acc.x * inv_spp);
        int g8 = to_u8(acc.y * inv_spp);
        int b8 = to_u8(acc.z * inv_spp);
        lum += (0.2126 * (double)r8 + 0.7152 * (double)g8 + 0.0722 * (double)b8) / 255.0;
        fnv_b(&h_hi, &h_lo, r8);
        fnv_b(&h_hi, &h_lo, g8);
        fnv_b(&h_hi, &h_lo, b8);
    }
    int64_t mean_lum_e6 = (int64_t)(lum / (double)(IMG_W * IMG_H) * 1.0e6 + 0.5);
    printf("pbr_mis_nee scale=%d width=%d height=%d spp=%d prims=%d max_bounces=%d\n",
           scale, IMG_W, IMG_H, spp, sc.n_prims, MAX_BOUNCES);
    printf("result rays=%lld nee_rays=%lld nee_vis=%lld bsdf_lhits=%lld prim_tests=%lld "
           "rr_terms=%lld mean_lum_e6=%lld fnv64=%08x%08x\n",
           (long long)cnt.rays, (long long)cnt.nee_rays, (long long)cnt.nee_vis,
           (long long)cnt.bsdf_lhits, (long long)cnt.prim_tests, (long long)cnt.rr_terms,
           (long long)mean_lum_e6, h_hi, h_lo);
    return 0;
}
