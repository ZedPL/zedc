#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define IMG_W 48
#define IMG_H 48
#define MAX_PRIMS 48
#define MAX_NODES 96
#define MAX_BOUNCES 4
#define PI_D 3.14159265358979323846
#define INV_PI_D 0.31830988618379067154
#define LIGHT_HALF 0.35
#define LIGHT_Y 1.995
#define LIGHT_AREA 0.49

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    uint64_t state;
    uint64_t inc;
} Pcg;

typedef struct {
    Vec3 p0, p1, p2;
    Vec3 bmin, bmax, cent;
    int kind;
    int mat;
} Prim;

typedef struct {
    Vec3 bmin, bmax;
    int left, right, is_leaf;
} BvhNode;

typedef struct {
    Prim prims[MAX_PRIMS];
    int n_prims;
    BvhNode nodes[MAX_NODES];
    int prim_idx[MAX_PRIMS];
    int n_nodes;
} Scene;

typedef struct {
    Vec3 alb, em;
    double met, rgh;
} Mat;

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
static inline double vax(Vec3 v, int ax) { return ax == 0 ? v.x : (ax == 1 ? v.y : v.z); }

static inline Vec3 vnorm(Vec3 a) {
    double l = sqrt(vdot(a, a));
    return l <= 1.0e-12 ? v3(0.0, 0.0, 0.0) : vmul(a, 1.0 / l);
}

static inline double sinv(double d) {
    if (d > -1.0e-12 && d < 1.0e-12) return d < 0.0 ? -1.0e12 : 1.0e12;
    return 1.0 / d;
}

static inline double pcg_draw(Pcg *r) {
    uint64_t old = r->state;
    uint32_t xs = (uint32_t)(((old >> 18u) ^ old) >> 27u);
    uint32_t rot = (uint32_t)(old >> 59u);
    uint32_t u32 = (xs >> rot) | (xs << ((32u - rot) & 31u));
    r->state = old * 6364136223846793005ULL + r->inc;
    return (double)u32 * (1.0 / 4294967296.0);
}

static void sample_disk(Pcg *r, double *ox, double *oy) {
    for (int i = 0; i < 64; i++) {
        double u0 = pcg_draw(r);
        double u1 = pcg_draw(r);
        double dx = 2.0 * u0 - 1.0;
        double dy = 2.0 * u1 - 1.0;
        double r2 = dx * dx + dy * dy;
        if (r2 > 1.0e-12 && r2 < 1.0) {
            *ox = dx;
            *oy = dy;
            return;
        }
    }
    *ox = 0.0;
    *oy = 0.0;
}

static Vec3 onb_dir(Vec3 n, double sx, double sy, double sz) {
    Vec3 up = (n.x > 0.1 || n.x < -0.1) ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 u = vnorm(vcross(up, n));
    Vec3 v = vcross(n, u);
    return vadd(vadd(vmul(u, sx), vmul(v, sy)), vmul(n, sz));
}

static Mat get_mat(int id) {
    Mat m = {v3(0.73, 0.73, 0.73), v3(0.0, 0.0, 0.0), 0.0, 0.90};
    if (id == 1) { m.alb = v3(0.65, 0.09, 0.09); }
    else if (id == 2) { m.alb = v3(0.12, 0.46, 0.15); }
    else if (id == 3) { m.alb = v3(0.0, 0.0, 0.0); m.em = v3(16.0, 14.5, 11.5); m.rgh = 1.0; }
    else if (id == 4) { m.alb = v3(0.78, 0.74, 0.68); m.met = 0.05; m.rgh = 0.32; }
    else if (id == 5) { m.alb = v3(0.96, 0.76, 0.34); m.met = 0.94; m.rgh = 0.20; }
    else if (id == 6) { m.alb = v3(0.16, 0.40, 0.88); m.met = 0.06; m.rgh = 0.15; }
    else if (id == 7) { m.alb = v3(0.72, 0.70, 0.66); m.met = 0.02; m.rgh = 0.55; }
    else if (id == 8) { m.alb = v3(0.88, 0.48, 0.34); m.met = 0.85; m.rgh = 0.38; }
    return m;
}

static void add_tri(Scene *sc, Vec3 a, Vec3 b, Vec3 c, int mat) {
    Prim *p = &sc->prims[sc->n_prims++];
    Vec3 eps = v3(1.0e-4, 1.0e-4, 1.0e-4);
    p->p0 = a;
    p->p1 = vsub(b, a);
    p->p2 = vsub(c, a);
    p->bmin = vsub(vmin3(vmin3(a, b), c), eps);
    p->bmax = vadd(vmax3(vmax3(a, b), c), eps);
    p->cent = vmul(vadd(vadd(a, b), c), 1.0 / 3.0);
    p->kind = 0;
    p->mat = mat;
}

static void add_quad(Scene *sc, Vec3 a, Vec3 b, Vec3 c, Vec3 d, int mat) {
    add_tri(sc, a, b, c, mat);
    add_tri(sc, a, c, d, mat);
}

static void add_sphere(Scene *sc, Vec3 ctr, double r, int mat) {
    Prim *p = &sc->prims[sc->n_prims++];
    Vec3 rv = v3(r, r, r);
    p->p0 = ctr;
    p->p1 = v3(r, r * r, 1.0 / r);
    p->p2 = v3(0.0, 0.0, 0.0);
    p->bmin = vsub(ctr, rv);
    p->bmax = vadd(ctr, rv);
    p->cent = ctr;
    p->kind = 1;
    p->mat = mat;
}

static Vec3 box_pt(Vec3 cen, Vec3 ext, double ca, double sa, double sx, double sy, double sz) {
    return v3(
        cen.x + ext.x * sx * ca - ext.z * sz * sa,
        cen.y + ext.y * sy,
        cen.z + ext.x * sx * sa + ext.z * sz * ca
    );
}

static void add_rot_box(Scene *sc, Vec3 cen, Vec3 ext, double ca, double sa, int mat) {
    Vec3 c0 = box_pt(cen, ext, ca, sa, -1.0, -1.0, -1.0);
    Vec3 c1 = box_pt(cen, ext, ca, sa,  1.0, -1.0, -1.0);
    Vec3 c2 = box_pt(cen, ext, ca, sa,  1.0, -1.0,  1.0);
    Vec3 c3 = box_pt(cen, ext, ca, sa, -1.0, -1.0,  1.0);
    Vec3 c4 = box_pt(cen, ext, ca, sa, -1.0,  1.0, -1.0);
    Vec3 c5 = box_pt(cen, ext, ca, sa,  1.0,  1.0, -1.0);
    Vec3 c6 = box_pt(cen, ext, ca, sa,  1.0,  1.0,  1.0);
    Vec3 c7 = box_pt(cen, ext, ca, sa, -1.0,  1.0,  1.0);
    add_quad(sc, c0, c3, c2, c1, mat);
    add_quad(sc, c4, c5, c6, c7, mat);
    add_quad(sc, c0, c1, c5, c4, mat);
    add_quad(sc, c2, c3, c7, c6, mat);
    add_quad(sc, c3, c0, c4, c7, mat);
    add_quad(sc, c1, c2, c6, c5, mat);
}

static void build_scene(Scene *sc) {
    sc->n_prims = 0;
    sc->n_nodes = 0;
    add_quad(sc, v3(-1.0, 0.0, -1.0), v3(1.0, 0.0, -1.0), v3(1.0, 0.0, 1.0), v3(-1.0, 0.0, 1.0), 0);
    add_quad(sc, v3(-1.0, 2.0,  1.0), v3(1.0, 2.0,  1.0), v3(1.0, 2.0, -1.0), v3(-1.0, 2.0, -1.0), 0);
    add_quad(sc, v3(-1.0, 0.0, -1.0), v3(-1.0, 2.0, -1.0), v3(1.0, 2.0, -1.0), v3(1.0, 0.0, -1.0), 0);
    add_quad(sc, v3(-1.0, 0.0,  1.0), v3(-1.0, 2.0,  1.0), v3(-1.0, 2.0, -1.0), v3(-1.0, 0.0, -1.0), 1);
    add_quad(sc, v3( 1.0, 0.0, -1.0), v3( 1.0, 2.0, -1.0), v3( 1.0, 2.0,  1.0), v3( 1.0, 0.0,  1.0), 2);
    double e = LIGHT_HALF;
    add_quad(sc, v3(-e, LIGHT_Y, e), v3(e, LIGHT_Y, e), v3(e, LIGHT_Y, -e), v3(-e, LIGHT_Y, -e), 3);
    add_rot_box(sc, v3(-0.36, 0.56, -0.32), v3(0.28, 0.56, 0.28), 0.9396926207859084, 0.3420201433256687, 4);
    add_rot_box(sc, v3(0.36, 0.28, 0.22), v3(0.27, 0.28, 0.27), 0.9396926207859084, -0.3420201433256687, 7);
    add_sphere(sc, v3(0.36, 0.80, 0.22), 0.24, 5);
    add_sphere(sc, v3(-0.42, 0.24, 0.38), 0.24, 6);
    add_sphere(sc, v3(0.08, 0.20, -0.45), 0.20, 8);
    for (int i = 0; i < sc->n_prims; i++) sc->prim_idx[i] = i;
}

static int build_bvh_node(Scene *sc, int start, int count) {
    int nid = sc->n_nodes++;
    Vec3 bmn = v3(1.0e30, 1.0e30, 1.0e30);
    Vec3 bmx = v3(-1.0e30, -1.0e30, -1.0e30);
    Vec3 cmn = bmn, cmx = bmx;
    for (int i = 0; i < count; i++) {
        Prim *p = &sc->prims[sc->prim_idx[start + i]];
        bmn = vmin3(bmn, p->bmin);
        bmx = vmax3(bmx, p->bmax);
        cmn = vmin3(cmn, p->cent);
        cmx = vmax3(cmx, p->cent);
    }
    sc->nodes[nid].bmin = bmn;
    sc->nodes[nid].bmax = bmx;
    if (count <= 2 || sc->n_nodes + 2 >= MAX_NODES) {
        sc->nodes[nid].left = start;
        sc->nodes[nid].right = count;
        sc->nodes[nid].is_leaf = 1;
        return nid;
    }
    Vec3 ext = vsub(cmx, cmn);
    int ax = 0;
    if (ext.y > ext.x && ext.y >= ext.z) ax = 1;
    else if (ext.z > ext.x && ext.z > ext.y) ax = 2;
    double split = 0.5 * (vax(cmn, ax) + vax(cmx, ax));
    int i = start;
    int j = start + count - 1;
    while (i <= j) {
        if (vax(sc->prims[sc->prim_idx[i]].cent, ax) < split) {
            i++;
        } else {
            int tmp = sc->prim_idx[i];
            sc->prim_idx[i] = sc->prim_idx[j];
            sc->prim_idx[j] = tmp;
            j--;
        }
    }
    int left_cnt = i - start;
    if (left_cnt <= 0 || left_cnt >= count) left_cnt = count / 2;
    int lc = build_bvh_node(sc, start, left_cnt);
    int rc = build_bvh_node(sc, start + left_cnt, count - left_cnt);
    sc->nodes[nid].left = lc;
    sc->nodes[nid].right = rc;
    sc->nodes[nid].is_leaf = 0;
    return nid;
}

static inline double hit_aabb(Vec3 bmn, Vec3 bmx, Vec3 ro, Vec3 invd, double tmax) {
    double tx1 = (bmn.x - ro.x) * invd.x, tx2 = (bmx.x - ro.x) * invd.x;
    double tmin = fmin2(tx1, tx2), tmax1 = fmax2(tx1, tx2);
    double ty1 = (bmn.y - ro.y) * invd.y, ty2 = (bmx.y - ro.y) * invd.y;
    tmin = fmax2(tmin, fmin2(ty1, ty2));
    tmax1 = fmin2(tmax1, fmax2(ty1, ty2));
    double tz1 = (bmn.z - ro.z) * invd.z, tz2 = (bmx.z - ro.z) * invd.z;
    tmin = fmax2(tmin, fmin2(tz1, tz2));
    tmax1 = fmin2(tmax1, fmax2(tz1, tz2));
    if (tmax1 >= fmax2(tmin, 1.0e-5) && tmin < tmax) return fmax2(tmin, 0.0);
    return -1.0;
}

static double hit_prim(const Prim *p, Vec3 ro, Vec3 rd, double tmax, Vec3 *out_n) {
    if (p->kind == 0) {
        Vec3 h = vcross(rd, p->p2);
        double det = vdot(p->p1, h);
        if (det > -1.0e-9 && det < 1.0e-9) return -1.0;
        double inv_det = 1.0 / det;
        Vec3 s = vsub(ro, p->p0);
        double u = vdot(s, h) * inv_det;
        if (u < 0.0 || u > 1.0) return -1.0;
        Vec3 q = vcross(s, p->p1);
        double v = vdot(rd, q) * inv_det;
        if (v < 0.0 || u + v > 1.0) return -1.0;
        double t = vdot(p->p2, q) * inv_det;
        if (t <= 1.0e-5 || t >= tmax) return -1.0;
        Vec3 n = vnorm(vcross(p->p1, p->p2));
        *out_n = vdot(n, rd) > 0.0 ? vmul(n, -1.0) : n;
        return t;
    } else {
        Vec3 oc = vsub(ro, p->p0);
        double b = vdot(oc, rd);
        double c = vdot(oc, oc) - p->p1.y;
        double disc = b * b - c;
        if (disc < 0.0) return -1.0;
        double sq = sqrt(disc);
        double t = -b - sq;
        if (t <= 1.0e-5 || t >= tmax) t = -b + sq;
        if (t <= 1.0e-5 || t >= tmax) return -1.0;
        Vec3 hp = vadd(ro, vmul(rd, t));
        *out_n = vmul(vsub(hp, p->p0), p->p1.z);
        return t;
    }
}

typedef struct {
    int hit;
    double t;
    int mat;
    Vec3 n;
    int64_t bt;
    int64_t pt;
} HitInfo;

static HitInfo bvh_trace(const Scene *sc, Vec3 ro, Vec3 rd, double tmax, int any_hit) {
    HitInfo res = {0, tmax, -1, v3(0.0, 0.0, 0.0), 0, 0};
    Vec3 invd = v3(sinv(rd.x), sinv(rd.y), sinv(rd.z));
    res.bt++;
    if (hit_aabb(sc->nodes[0].bmin, sc->nodes[0].bmax, ro, invd, res.t) < 0.0) return res;
    int stk[32];
    int sp = 0;
    stk[sp++] = 0;
    while (sp > 0) {
        int nid = stk[--sp];
        const BvhNode *nd = &sc->nodes[nid];
        if (nd->is_leaf) {
            for (int i = 0; i < nd->right; i++) {
                const Prim *p = &sc->prims[sc->prim_idx[nd->left + i]];
                res.pt++;
                Vec3 n;
                double t = hit_prim(p, ro, rd, res.t, &n);
                if (t > 0.0) {
                    res.hit = 1;
                    res.t = t;
                    res.mat = p->mat;
                    res.n = n;
                    if (any_hit) return res;
                }
            }
        } else {
            res.bt += 2;
            double tl = hit_aabb(sc->nodes[nd->left].bmin, sc->nodes[nd->left].bmax, ro, invd, res.t);
            double tr = hit_aabb(sc->nodes[nd->right].bmin, sc->nodes[nd->right].bmax, ro, invd, res.t);
            if (tl >= 0.0 && tr >= 0.0) {
                if (tl < tr) {
                    stk[sp++] = nd->right;
                    stk[sp++] = nd->left;
                } else {
                    stk[sp++] = nd->left;
                    stk[sp++] = nd->right;
                }
            } else if (tl >= 0.0) {
                stk[sp++] = nd->left;
            } else if (tr >= 0.0) {
                stk[sp++] = nd->right;
            }
        }
    }
    return res;
}

static inline Vec3 schlick(Vec3 f0, double om) {
    double om2 = om * om;
    double f5 = om2 * om2 * om;
    return v3(f0.x + (1.0 - f0.x) * f5, f0.y + (1.0 - f0.y) * f5, f0.z + (1.0 - f0.z) * f5);
}

static inline double g1_ggx(double nd, double a2) {
    return 2.0 * nd / (nd + sqrt(a2 + (1.0 - a2) * nd * nd));
}

static inline double spec_prob(Mat m) {
    return clamp_d(0.15 + 0.80 * m.met + 0.35 * (1.0 - m.rgh), 0.15, 0.92);
}

static inline double mis_w(double a, double b) {
    double a2 = a * a;
    double d = a2 + b * b;
    return d > 1.0e-24 ? a2 / d : 0.0;
}

static Vec3 eval_brdf_pdf(Vec3 n, Vec3 wo, Vec3 wi, Mat m, double *out_pdf) {
    double ndv = vdot(n, wo);
    double ndl = vdot(n, wi);
    if (ndv <= 1.0e-6 || ndl <= 1.0e-6) {
        *out_pdf = 0.0;
        return v3(0.0, 0.0, 0.0);
    }
    Vec3 h = vnorm(vadd(wo, wi));
    double ndh = fmax2(vdot(n, h), 1.0e-6);
    double vdh = fmax2(vdot(wo, h), 1.0e-6);
    double a = m.rgh * m.rgh;
    double a2 = a * a;
    double den = ndh * ndh * (a2 - 1.0) + 1.0;
    double d_ggx = a2 / (PI_D * den * den);
    double g = g1_ggx(ndv, a2) * g1_ggx(ndl, a2);
    Vec3 f0 = vadd(vmul(v3(0.04, 0.04, 0.04), 1.0 - m.met), vmul(m.alb, m.met));
    Vec3 fres = schlick(f0, 1.0 - vdh);
    Vec3 spec = vmul(fres, d_ggx * g / (4.0 * ndv * ndl));
    Vec3 kd = vmul(vsub(v3(1.0, 1.0, 1.0), fres), (1.0 - m.met) * INV_PI_D);
    Vec3 diff = vmul3(kd, m.alb);
    double ps = spec_prob(m);
    *out_pdf = ps * (d_ggx * ndh / (4.0 * vdh)) + (1.0 - ps) * (ndl * INV_PI_D);
    return vadd(spec, diff);
}

typedef struct {
    Vec3 col;
    int64_t rays, s_rays, bt, pt, rr;
} PathRes;

static PathRes trace_path(const Scene *sc, Vec3 ro0, Vec3 rd0, Pcg *rng) {
    PathRes pr = {v3(0.0, 0.0, 0.0), 0, 0, 0, 0, 0};
    Vec3 ro = ro0, rd = rd0;
    Vec3 thru = v3(1.0, 1.0, 1.0);
    double prev_pdf = 0.0;
    Vec3 light_em = v3(16.0, 14.5, 11.5);

    for (int b = 0; b < MAX_BOUNCES; b++) {
        pr.rays++;
        HitInfo hi = bvh_trace(sc, ro, rd, 1.0e20, 0);
        pr.bt += hi.bt;
        pr.pt += hi.pt;
        if (!hi.hit) break;

        Mat m = get_mat(hi.mat);
        if (hi.mat == 3) {
            if (b == 0) {
                pr.col = vadd(pr.col, vmul3(thru, m.em));
            } else if (rd.y > 1.0e-6) {
                double pdf_l = (hi.t * hi.t) / (LIGHT_AREA * rd.y);
                double w = mis_w(prev_pdf, pdf_l);
                pr.col = vadd(pr.col, vmul(vmul3(thru, m.em), w));
            }
            break;
        }

        Vec3 hp = vadd(ro, vmul(rd, hi.t));
        Vec3 n = hi.n;
        Vec3 wo = vmul(rd, -1.0);

        /* NEE direct light sampling with MIS */
        double lu0 = pcg_draw(rng);
        double lu1 = pcg_draw(rng);
        Vec3 lp = v3(-LIGHT_HALF + lu0 * (2.0 * LIGHT_HALF), LIGHT_Y - 1.0e-3,
                     -LIGHT_HALF + lu1 * (2.0 * LIGHT_HALF));
        Vec3 to_l = vsub(lp, hp);
        double dist2 = vdot(to_l, to_l);
        double dist = sqrt(dist2);
        Vec3 lwi = vmul(to_l, 1.0 / dist);
        double ndl = vdot(n, lwi);
        double cos_l = lwi.y;
        if (ndl > 1.0e-6 && cos_l > 1.0e-6) {
            pr.s_rays++;
            HitInfo sh = bvh_trace(sc, vadd(hp, vmul(n, 1.0e-4)), lwi, dist - 2.0e-3, 1);
            pr.bt += sh.bt;
            pr.pt += sh.pt;
            if (!sh.hit) {
                double pdf_l = dist2 / (LIGHT_AREA * cos_l);
                double pdf_b = 0.0;
                Vec3 brdf = eval_brdf_pdf(n, wo, lwi, m, &pdf_b);
                double w = mis_w(pdf_l, pdf_b);
                pr.col = vadd(pr.col, vmul(vmul3(vmul3(thru, brdf), light_em), ndl * w / pdf_l));
            }
        }

        /* Russian roulette for bounce >= 2 */
        if (b >= 2) {
            double p_rr = clamp_d(fmax2(thru.x, fmax2(thru.y, thru.z)), 0.1, 0.95);
            if (pcg_draw(rng) > p_rr) {
                pr.rr++;
                break;
            }
            thru = vmul(thru, 1.0 / p_rr);
        }

        /* Sample BSDF lobe (GGX specular vs cosine diffuse) */
        double ps = spec_prob(m);
        double u_lobe = pcg_draw(rng);
        double dx, dy;
        sample_disk(rng, &dx, &dy);
        double r2 = dx * dx + dy * dy;
        Vec3 wi;
        if (u_lobe < ps) {
            double a = m.rgh * m.rgh;
            double a2 = a * a;
            double cos_t2 = (1.0 - r2) / (1.0 + (a2 - 1.0) * r2);
            double cos_t = sqrt(fmax2(0.0, cos_t2));
            double sin_t = sqrt(fmax2(0.0, 1.0 - cos_t2));
            double inv_r = r2 > 1.0e-12 ? 1.0 / sqrt(r2) : 0.0;
            Vec3 hv = onb_dir(n, dx * inv_r * sin_t, dy * inv_r * sin_t, cos_t);
            wi = vsub(vmul(hv, 2.0 * vdot(wo, hv)), wo);
        } else {
            double sz = sqrt(fmax2(0.0, 1.0 - r2));
            wi = onb_dir(n, dx, dy, sz);
        }

        double wi_ndl = vdot(n, wi);
        if (wi_ndl <= 1.0e-6) break;
        double pdf_b = 0.0;
        Vec3 brdf = eval_brdf_pdf(n, wo, wi, m, &pdf_b);
        if (pdf_b <= 1.0e-10) break;
        thru = vmul(vmul3(thru, brdf), wi_ndl / pdf_b);
        prev_pdf = pdf_b;
        ro = vadd(hp, vmul(n, 1.0e-4));
        rd = wi;
    }
    return pr;
}

static inline int to_u8(double v) {
    double c = v < 0.0 ? 0.0 : v;
    double tm = clamp_d((c * (2.51 * c + 0.03)) / (c * (2.43 * c + 0.59) + 0.14), 0.0, 1.0);
    int iv = (int)(sqrt(tm) * 255.0 + 0.5);
    return iv < 0 ? 0 : (iv > 255 ? 255 : iv);
}

static inline uint64_t fnv_b(uint64_t h, int b) {
    return (h ^ (uint64_t)(b & 255)) * 1099511628211ULL;
}

static int parse_scale(const char *s) {
    int acc = 0;
    if (!s || !s[0]) return 1;
    for (int i = 0; s[i]; i++) {
        int d = s[i] - '0';
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int spp = 2 * scale;
    Scene sc;
    build_scene(&sc);
    build_bvh_node(&sc, 0, sc.n_prims);

    Vec3 cam_o = v3(0.0, 1.0, 2.85);
    double inv_w = 1.0 / (double)IMG_W;
    double inv_h = 1.0 / (double)IMG_H;
    double inv_s = 1.0 / (double)spp;
    int64_t tot_rays = 0, tot_srays = 0, tot_bt = 0, tot_pt = 0, tot_rr = 0;
    Vec3 rsum = v3(0.0, 0.0, 0.0);
    uint64_t hh = 14695981039346656037ULL;

    for (int idx = 0; idx < IMG_W * IMG_H; idx++) {
        int py = idx / IMG_W;
        int px = idx - py * IMG_W;
        uint32_t shi = 0x9e3779b9u ^ (uint32_t)((uint64_t)(idx + 1) * 2246822519ULL);
        uint32_t slo = 0x7f4a7c15u ^ (uint32_t)((uint64_t)(idx + 1) * 3266489917ULL);
        Pcg rng = {((uint64_t)shi << 32) | (uint64_t)slo, (uint64_t)(idx * 2 + 1)};
        Vec3 acc = v3(0.0, 0.0, 0.0);
        for (int s = 0; s < spp; s++) {
            double jx = pcg_draw(&rng);
            double jy = pcg_draw(&rng);
            double u = 2.0 * ((double)px + jx) * inv_w - 1.0;
            double v = 1.0 - 2.0 * ((double)py + jy) * inv_h;
            Vec3 rd = vnorm(v3(u, v, -1.85));
            PathRes pr = trace_path(&sc, cam_o, rd, &rng);
            acc = vadd(acc, pr.col);
            tot_rays += pr.rays;
            tot_srays += pr.s_rays;
            tot_bt += pr.bt;
            tot_pt += pr.pt;
            tot_rr += pr.rr;
        }
        Vec3 pcol = vmul(acc, inv_s);
        rsum = vadd(rsum, pcol);
        hh = fnv_b(fnv_b(fnv_b(hh, to_u8(pcol.x)), to_u8(pcol.y)), to_u8(pcol.z));
    }

    double inv_pix = 1.0 / (double)(IMG_W * IMG_H);
    int64_t mr = (int64_t)(rsum.x * inv_pix * 1.0e6 + 0.5);
    int64_t mg = (int64_t)(rsum.y * inv_pix * 1.0e6 + 0.5);
    int64_t mb = (int64_t)(rsum.z * inv_pix * 1.0e6 + 0.5);
    printf("render_pbr_pathtrace_mis scale=%d width=%d height=%d spp=%d prims=%d bvh_nodes=%d\n",
           scale, IMG_W, IMG_H, spp, sc.n_prims, sc.n_nodes);
    printf("stats rays=%lld shadow_rays=%lld box_tests=%lld prim_tests=%lld rr_kills=%lld\n",
           (long long)tot_rays, (long long)tot_srays, (long long)tot_bt,
           (long long)tot_pt, (long long)tot_rr);
    printf("radiance mean_r_e6=%lld mean_g_e6=%lld mean_b_e6=%lld fnv64=%016llx\n",
           (long long)mr, (long long)mg, (long long)mb, (unsigned long long)hh);
    return 0;
}
