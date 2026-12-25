// Spectral Photon-Mapping Global Illumination Renderer (8-wavelength CIE 1931 XYZ integration,
// Cauchy dispersive Fresnel dielectric refraction, balanced KD-tree photon gather, deterministic PCG32).
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_BANDS 8
#define MAX_PHOTON_BOUNCES 6
#define MAX_CAM_DEPTH 5
#define IMG_W 80
#define IMG_H 80

static const double PI_VAL = 3.14159265358979323846;
static const double RAY_EPS = 1.0e-4;
static const double GATHER_R = 0.16;
static const double GATHER_R2 = 0.0256;
static const double CONE_K = 1.1;
static const double CIE_Y_SUM = 2.6904;

// CIE 1931 2-deg color matching functions at 400, 440, 480, 520, 560, 600, 640, 680 nm.
static const double CIE_X[N_BANDS] = {0.0143, 0.3483, 0.0956, 0.0633, 0.5945, 1.0622, 0.4479, 0.0468};
static const double CIE_Y[N_BANDS] = {0.0004, 0.0230, 0.1390, 0.7100, 0.9950, 0.6310, 0.1750, 0.0170};
static const double CIE_Z[N_BANDS] = {0.0679, 1.7471, 0.8130, 0.0782, 0.0039, 0.0008, 0.0000, 0.0000};

static const double LAM_UM[N_BANDS] = {0.40, 0.44, 0.48, 0.52, 0.56, 0.60, 0.64, 0.68};

static const double SPEC_WHITE[N_BANDS] = {0.72, 0.74, 0.75, 0.75, 0.74, 0.73, 0.72, 0.70};
static const double SPEC_RED[N_BANDS]   = {0.08, 0.07, 0.08, 0.10, 0.16, 0.52, 0.76, 0.74};
static const double SPEC_GREEN[N_BANDS] = {0.09, 0.12, 0.24, 0.58, 0.52, 0.18, 0.10, 0.08};
static const double SPEC_EMIT[N_BANDS]  = {6.0, 9.5, 12.5, 14.5, 16.0, 17.5, 16.5, 13.0};
static const double SPEC_GLASS[N_BANDS] = {0.97, 0.98, 0.99, 0.99, 0.99, 0.98, 0.97, 0.96};
static const double SPEC_METAL[N_BANDS] = {0.78, 0.82, 0.86, 0.90, 0.93, 0.95, 0.95, 0.94};
static const double SPEC_BLUE[N_BANDS]  = {0.64, 0.72, 0.58, 0.28, 0.14, 0.10, 0.09, 0.08};

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    uint32_t hi, lo, inc;
} Pcg;

typedef struct {
    int ok;
    double t;
    int mat;
    Vec3 n;
} Hit;

typedef struct {
    double *px, *py, *pz;
    double *dx, *dy, *dz;
    double *pw;
    int *band;
    int count;
    int cap;
    int caustic_count;
    int refractions;
    int reflections;
    int tir_count;
} PhotonMap;

typedef struct {
    int *left;
    int *right;
    int *axis;
    int *pidx;
    int root;
} KdTree;

static double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static Vec3 v3(double x, double y, double z) {
    Vec3 v = {x, y, z};
    return v;
}

static Vec3 vadd(Vec3 a, Vec3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static Vec3 vsub(Vec3 a, Vec3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static Vec3 vmul(Vec3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static double vdot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static Vec3 vnorm(Vec3 a) {
    double l = sqrt(vdot(a, a));
    return l <= 1.0e-12 ? v3(0.0, 0.0, 0.0) : vmul(a, 1.0 / l);
}

static double mat_spec(int mat, int w) {
    if (mat == 1) return SPEC_RED[w];
    if (mat == 2) return SPEC_GREEN[w];
    if (mat == 3) return SPEC_EMIT[w];
    if (mat == 4) return SPEC_GLASS[w];
    if (mat == 5) return SPEC_METAL[w];
    if (mat == 6) return SPEC_BLUE[w];
    return SPEC_WHITE[w];
}

static double glass_ior(int w) {
    double l = LAM_UM[w];
    return 1.58 + 0.024 / (l * l);
}

static double pcg_draw(Pcg *r) {
    uint32_t xlo = r->lo ^ ((r->lo >> 18) | ((r->hi & 262143u) << 14));
    uint32_t xs = (xlo >> 27) | (((r->hi ^ (r->hi >> 18)) & 134217727u) << 5);
    uint32_t rot = r->hi >> 27;
    uint32_t u32 = (xs >> rot) | (xs << ((32u - rot) & 31u));
    uint64_t a0 = r->lo & 65535u, a1 = r->lo >> 16;
    uint64_t a2 = r->hi & 65535u, a3 = r->hi >> 16;
    uint64_t p0 = a0 * 32557u + (r->inc & 65535u);
    uint64_t p1 = a0 * 19605u + a1 * 32557u + (r->inc >> 16) + (p0 >> 16);
    uint64_t p2 = a0 * 62509u + a1 * 19605u + a2 * 32557u + (p1 >> 16);
    uint64_t p3 = a0 * 22609u + a1 * 62509u + a2 * 19605u + a3 * 32557u + (p2 >> 16);
    r->lo = (uint32_t)((p0 & 65535u) | ((p1 & 65535u) << 16));
    r->hi = (uint32_t)((p2 & 65535u) | ((p3 & 65535u) << 16));
    return (double)u32 * (1.0 / 4294967296.0);
}

static Vec3 sample_cosine_hemi(Vec3 n, Pcg *rng) {
    double dx = 0.0, dy = 0.0;
    for (int i = 0; i < 64; i++) {
        double u0 = pcg_draw(rng);
        double u1 = pcg_draw(rng);
        double x = 2.0 * u0 - 1.0;
        double y = 2.0 * u1 - 1.0;
        double r2 = x * x + y * y;
        if (r2 > 1.0e-12 && r2 < 1.0) {
            dx = x;
            dy = y;
            break;
        }
    }
    double z2 = 1.0 - dx * dx - dy * dy;
    double dz = z2 > 0.0 ? sqrt(z2) : 0.0;
    Vec3 ref = (n.x > 0.1 || n.x < -0.1) ? v3(0.0, 1.0, 0.0) : v3(1.0, 0.0, 0.0);
    Vec3 u = vnorm(vcross(ref, n));
    Vec3 v = vcross(n, u);
    return vnorm(vadd(vadd(vmul(u, dx), vmul(v, dy)), vmul(n, dz)));
}

static Hit hit_sphere(Vec3 ro, Vec3 rd, Vec3 c, double r, int mat, Hit best) {
    Vec3 oc = vsub(ro, c);
    double b = vdot(oc, rd);
    double cc = vdot(oc, oc) - r * r;
    double disc = b * b - cc;
    if (disc <= 0.0) return best;
    double sq = sqrt(disc);
    double t = -b - sq;
    if (t <= RAY_EPS) t = -b + sq;
    if (t > RAY_EPS && t < best.t) {
        Vec3 p = vadd(ro, vmul(rd, t));
        best.ok = 1;
        best.t = t;
        best.mat = mat;
        best.n = vmul(vsub(p, c), 1.0 / r);
    }
    return best;
}

static Hit intersect_scene(Vec3 ro, Vec3 rd) {
    Hit best = {0, 1.0e20, -1, {0.0, 0.0, 0.0}};
    best = hit_sphere(ro, rd, v3(-0.36, 0.42, -1.02), 0.42, 4, best);
    best = hit_sphere(ro, rd, v3(0.48, 0.36, -1.36), 0.36, 5, best);
    best = hit_sphere(ro, rd, v3(0.30, 0.24, -0.64), 0.24, 6, best);

    if (rd.y < -1.0e-12 || rd.y > 1.0e-12) {
        double t = -ro.y / rd.y;
        if (t > RAY_EPS && t < best.t) {
            double x = ro.x + t * rd.x, z = ro.z + t * rd.z;
            if (x >= -1.0 && x <= 1.0 && z >= -2.0 && z <= 0.0) {
                best.ok = 1; best.t = t; best.mat = 0; best.n = v3(0.0, 1.0, 0.0);
            }
        }
        double tl = (1.999 - ro.y) / rd.y;
        if (tl > RAY_EPS && tl < best.t) {
            double x = ro.x + tl * rd.x, z = ro.z + tl * rd.z;
            if (x >= -0.36 && x <= 0.36 && z >= -1.36 && z <= -0.64) {
                best.ok = 1; best.t = tl; best.mat = 3; best.n = v3(0.0, -1.0, 0.0);
            }
        }
        double tc = (2.0 - ro.y) / rd.y;
        if (tc > RAY_EPS && tc < best.t) {
            double x = ro.x + tc * rd.x, z = ro.z + tc * rd.z;
            if (x >= -1.0 && x <= 1.0 && z >= -2.0 && z <= 0.0) {
                best.ok = 1; best.t = tc; best.mat = 0; best.n = v3(0.0, -1.0, 0.0);
            }
        }
    }
    if (rd.x < -1.0e-12 || rd.x > 1.0e-12) {
        double t1 = (-1.0 - ro.x) / rd.x;
        if (t1 > RAY_EPS && t1 < best.t) {
            double y = ro.y + t1 * rd.y, z = ro.z + t1 * rd.z;
            if (y >= 0.0 && y <= 2.0 && z >= -2.0 && z <= 0.0) {
                best.ok = 1; best.t = t1; best.mat = 1; best.n = v3(1.0, 0.0, 0.0);
            }
        }
        double t2 = (1.0 - ro.x) / rd.x;
        if (t2 > RAY_EPS && t2 < best.t) {
            double y = ro.y + t2 * rd.y, z = ro.z + t2 * rd.z;
            if (y >= 0.0 && y <= 2.0 && z >= -2.0 && z <= 0.0) {
                best.ok = 1; best.t = t2; best.mat = 2; best.n = v3(-1.0, 0.0, 0.0);
            }
        }
    }
    if (rd.z < -1.0e-12 || rd.z > 1.0e-12) {
        double tb = (-2.0 - ro.z) / rd.z;
        if (tb > RAY_EPS && tb < best.t) {
            double x = ro.x + tb * rd.x, y = ro.y + tb * rd.y;
            if (x >= -1.0 && x <= 1.0 && y >= 0.0 && y <= 2.0) {
                best.ok = 1; best.t = tb; best.mat = 0; best.n = v3(0.0, 0.0, 1.0);
            }
        }
    }
    return best;
}

static void pm_push(PhotonMap *pm, Vec3 p, Vec3 d, double power, int band, int is_caustic) {
    if (pm->count >= pm->cap) {
        int ncap = pm->cap == 0 ? 4096 : pm->cap * 2;
        pm->px = (double *)realloc(pm->px, (size_t)ncap * sizeof(double));
        pm->py = (double *)realloc(pm->py, (size_t)ncap * sizeof(double));
        pm->pz = (double *)realloc(pm->pz, (size_t)ncap * sizeof(double));
        pm->dx = (double *)realloc(pm->dx, (size_t)ncap * sizeof(double));
        pm->dy = (double *)realloc(pm->dy, (size_t)ncap * sizeof(double));
        pm->dz = (double *)realloc(pm->dz, (size_t)ncap * sizeof(double));
        pm->pw = (double *)realloc(pm->pw, (size_t)ncap * sizeof(double));
        pm->band = (int *)realloc(pm->band, (size_t)ncap * sizeof(int));
        pm->cap = ncap;
    }
    int i = pm->count++;
    pm->px[i] = p.x; pm->py[i] = p.y; pm->pz[i] = p.z;
    pm->dx[i] = d.x; pm->dy[i] = d.y; pm->dz[i] = d.z;
    pm->pw[i] = power;
    pm->band[i] = band;
    if (is_caustic) pm->caustic_count++;
}

static double fresnel_dielectric(double cos_i, double eta_i, double eta_t, double cos_t) {
    double r_par = (eta_t * cos_i - eta_i * cos_t) / (eta_t * cos_i + eta_i * cos_t);
    double r_perp = (eta_i * cos_i - eta_t * cos_t) / (eta_i * cos_i + eta_t * cos_t);
    return 0.5 * (r_par * r_par + r_perp * r_perp);
}

static void trace_photons(PhotonMap *pm, int n_photons, Pcg *rng) {
    double light_area = 0.72 * 0.72;
    double inv_per_band = (double)N_BANDS / (double)n_photons;
    for (int i = 0; i < n_photons; i++) {
        int band = i & 7;
        double u0 = pcg_draw(rng);
        double u1 = pcg_draw(rng);
        Vec3 ro = v3(-0.36 + 0.72 * u0, 1.998, -1.36 + 0.72 * u1);
        Vec3 rd = sample_cosine_hemi(v3(0.0, -1.0, 0.0), rng);
        double power = SPEC_EMIT[band] * light_area * PI_VAL * inv_per_band;
        int had_spec = 0;

        for (int b = 0; b < MAX_PHOTON_BOUNCES; b++) {
            Hit h = intersect_scene(ro, rd);
            if (!h.ok || h.mat == 3) break;
            Vec3 p = vadd(ro, vmul(rd, h.t));
            if (h.mat == 4) {
                double ior = glass_ior(band);
                double dn = vdot(rd, h.n);
                int entering = dn < 0.0;
                Vec3 nf = entering ? h.n : vmul(h.n, -1.0);
                double cos_i = entering ? -dn : dn;
                double eta_i = entering ? 1.0 : ior;
                double eta_t = entering ? ior : 1.0;
                double eta = eta_i / eta_t;
                double sin2_t = eta * eta * (1.0 - cos_i * cos_i);
                power = power * SPEC_GLASS[band];
                had_spec = 1;
                if (sin2_t >= 1.0) {
                    rd = vnorm(vsub(rd, vmul(nf, 2.0 * vdot(rd, nf))));
                    ro = vadd(p, vmul(nf, RAY_EPS));
                    pm->tir_count++;
                } else {
                    double cos_t = sqrt(1.0 - sin2_t);
                    double fr = fresnel_dielectric(cos_i, eta_i, eta_t, cos_t);
                    double u = pcg_draw(rng);
                    if (u < fr) {
                        rd = vnorm(vsub(rd, vmul(nf, 2.0 * vdot(rd, nf))));
                        ro = vadd(p, vmul(nf, RAY_EPS));
                        pm->reflections++;
                    } else {
                        rd = vnorm(vadd(vmul(rd, eta), vmul(nf, eta * cos_i - cos_t)));
                        ro = vsub(p, vmul(nf, RAY_EPS));
                        pm->refractions++;
                    }
                }
            } else if (h.mat == 5) {
                Vec3 nf = vdot(rd, h.n) < 0.0 ? h.n : vmul(h.n, -1.0);
                rd = vnorm(vsub(rd, vmul(nf, 2.0 * vdot(rd, nf))));
                ro = vadd(p, vmul(nf, RAY_EPS));
                power = power * SPEC_METAL[band];
                had_spec = 1;
                pm->reflections++;
            } else {
                Vec3 nf = vdot(rd, h.n) < 0.0 ? h.n : vmul(h.n, -1.0);
                pm_push(pm, p, rd, power, band, had_spec);
                double rho = mat_spec(h.mat, band);
                double u = pcg_draw(rng);
                if (u >= rho) break;
                rd = sample_cosine_hemi(nf, rng);
                ro = vadd(p, vmul(nf, RAY_EPS));
                had_spec = 0;
            }
        }
    }
}

static double photon_coord(const PhotonMap *pm, int idx, int axis) {
    if (axis == 0) return pm->px[idx];
    if (axis == 1) return pm->py[idx];
    return pm->pz[idx];
}

static void quickselect_ord(int *ord, const PhotonMap *pm, int lo, int hi, int k, int axis) {
    while (lo < hi) {
        int piv_idx = lo + (hi - lo) / 2;
        int piv_p = ord[piv_idx];
        double piv_v = photon_coord(pm, piv_p, axis);
        ord[piv_idx] = ord[hi];
        ord[hi] = piv_p;
        int store = lo;
        for (int i = lo; i < hi; i++) {
            double v = photon_coord(pm, ord[i], axis);
            if (v < piv_v || (v == piv_v && ord[i] < piv_p)) {
                int tmp = ord[store];
                ord[store] = ord[i];
                ord[i] = tmp;
                store++;
            }
        }
        ord[hi] = ord[store];
        ord[store] = piv_p;
        if (store == k) return;
        if (k < store) hi = store - 1;
        else lo = store + 1;
    }
}

static KdTree build_kdtree(const PhotonMap *pm) {
    int n = pm->count;
    KdTree kd;
    kd.left = (int *)malloc((size_t)n * sizeof(int));
    kd.right = (int *)malloc((size_t)n * sizeof(int));
    kd.axis = (int *)malloc((size_t)n * sizeof(int));
    kd.pidx = (int *)malloc((size_t)n * sizeof(int));
    kd.root = n > 0 ? (n - 1) / 2 : -1;
    if (n == 0) return kd;

    int *ord = (int *)malloc((size_t)n * sizeof(int));
    for (int i = 0; i < n; i++) ord[i] = i;

    int st_lo[128], st_hi[128];
    int sp = 0;
    st_lo[sp] = 0;
    st_hi[sp] = n - 1;
    sp++;

    while (sp > 0) {
        sp--;
        int lo = st_lo[sp];
        int hi = st_hi[sp];
        int mid = lo + (hi - lo) / 2;
        if (lo == hi) {
            kd.axis[mid] = 0;
            kd.pidx[mid] = ord[mid];
            kd.left[mid] = -1;
            kd.right[mid] = -1;
            continue;
        }
        double minx = 1.0e20, maxx = -1.0e20;
        double miny = 1.0e20, maxy = -1.0e20;
        double minz = 1.0e20, maxz = -1.0e20;
        for (int i = lo; i <= hi; i++) {
            int p = ord[i];
            double x = pm->px[p], y = pm->py[p], z = pm->pz[p];
            if (x < minx) minx = x;
            if (x > maxx) maxx = x;
            if (y < miny) miny = y;
            if (y > maxy) maxy = y;
            if (z < minz) minz = z;
            if (z > maxz) maxz = z;
        }
        double ex = maxx - minx, ey = maxy - miny, ez = maxz - minz;
        int ax = (ex >= ey && ex >= ez) ? 0 : (ey >= ez ? 1 : 2);
        quickselect_ord(ord, pm, lo, hi, mid, ax);
        kd.axis[mid] = ax;
        kd.pidx[mid] = ord[mid];
        if (lo < mid) {
            kd.left[mid] = lo + (mid - 1 - lo) / 2;
            st_lo[sp] = lo;
            st_hi[sp] = mid - 1;
            sp++;
        } else {
            kd.left[mid] = -1;
        }
        if (mid < hi) {
            kd.right[mid] = (mid + 1) + (hi - (mid + 1)) / 2;
            st_lo[sp] = mid + 1;
            st_hi[sp] = hi;
            sp++;
        } else {
            kd.right[mid] = -1;
        }
    }
    free(ord);
    return kd;
}

static void gather_photons_all(
    const PhotonMap *pm,
    const KdTree *kd,
    Vec3 pos,
    Vec3 n,
    int mat,
    double out_spec[N_BANDS],
    int64_t *nodes_visited,
    int64_t *hits_found
) {
    if (kd->root < 0) return;
    int stack[128];
    int sp = 0;
    stack[sp++] = kd->root;
    double inv_area = 1.0 / ((1.0 - 2.0 / (3.0 * CONE_K)) * PI_VAL * GATHER_R2);
    double inv_kr = 1.0 / (CONE_K * GATHER_R);

    while (sp > 0) {
        int nid = stack[--sp];
        (*nodes_visited)++;
        int p = kd->pidx[nid];
        double dx = pm->px[p] - pos.x;
        double dy = pm->py[p] - pos.y;
        double dz = pm->pz[p] - pos.z;
        double d2 = dx * dx + dy * dy + dz * dz;
        if (d2 < GATHER_R2) {
            double cos_in = -(pm->dx[p] * n.x + pm->dy[p] * n.y + pm->dz[p] * n.z);
            if (cos_in > 0.0) {
                double w_cone = 1.0 - sqrt(d2) * inv_kr;
                int b = pm->band[p];
                out_spec[b] += pm->pw[p] * w_cone * mat_spec(mat, b) * inv_area;
                (*hits_found)++;
            }
        }
        int ax = kd->axis[nid];
        double diff = (ax == 0) ? (pos.x - pm->px[p]) : (ax == 1 ? (pos.y - pm->py[p]) : (pos.z - pm->pz[p]));
        int near_c = diff < 0.0 ? kd->left[nid] : kd->right[nid];
        int far_c = diff < 0.0 ? kd->right[nid] : kd->left[nid];
        if (far_c >= 0 && diff * diff < GATHER_R2) stack[sp++] = far_c;
        if (near_c >= 0) stack[sp++] = near_c;
    }
}

static double gather_photons_band(
    const PhotonMap *pm,
    const KdTree *kd,
    Vec3 pos,
    Vec3 n,
    int mat,
    int band,
    int64_t *nodes_visited,
    int64_t *hits_found
) {
    if (kd->root < 0) return 0.0;
    int stack[128];
    int sp = 0;
    stack[sp++] = kd->root;
    double inv_area = 1.0 / ((1.0 - 2.0 / (3.0 * CONE_K)) * PI_VAL * GATHER_R2);
    double inv_kr = 1.0 / (CONE_K * GATHER_R);
    double acc = 0.0;
    double rho = mat_spec(mat, band);

    while (sp > 0) {
        int nid = stack[--sp];
        (*nodes_visited)++;
        int p = kd->pidx[nid];
        double dx = pm->px[p] - pos.x;
        double dy = pm->py[p] - pos.y;
        double dz = pm->pz[p] - pos.z;
        double d2 = dx * dx + dy * dy + dz * dz;
        if (d2 < GATHER_R2 && pm->band[p] == band) {
            double cos_in = -(pm->dx[p] * n.x + pm->dy[p] * n.y + pm->dz[p] * n.z);
            if (cos_in > 0.0) {
                double w_cone = 1.0 - sqrt(d2) * inv_kr;
                acc += pm->pw[p] * w_cone * rho * inv_area;
                (*hits_found)++;
            }
        }
        int ax = kd->axis[nid];
        double diff = (ax == 0) ? (pos.x - pm->px[p]) : (ax == 1 ? (pos.y - pm->py[p]) : (pos.z - pm->pz[p]));
        int near_c = diff < 0.0 ? kd->left[nid] : kd->right[nid];
        int far_c = diff < 0.0 ? kd->right[nid] : kd->left[nid];
        if (far_c >= 0 && diff * diff < GATHER_R2) stack[sp++] = far_c;
        if (near_c >= 0) stack[sp++] = near_c;
    }
    return acc;
}

static double direct_geom_factor(Vec3 pos, Vec3 n) {
    double gsum = 0.0;
    double sub_area = (0.72 * 0.72) * 0.25;
    for (int sy = 0; sy < 2; sy++) {
        for (int sx = 0; sx < 2; sx++) {
            double lx = -0.36 + (0.25 + 0.5 * (double)sx) * 0.72;
            double lz = -1.36 + (0.25 + 0.5 * (double)sy) * 0.72;
            Vec3 to_l = vsub(v3(lx, 1.998, lz), pos);
            double d2 = vdot(to_l, to_l);
            double dist = sqrt(d2);
            Vec3 ldir = vmul(to_l, 1.0 / dist);
            double cos_s = vdot(n, ldir);
            double cos_l = -ldir.y;
            if (cos_s > 0.0 && cos_l > 0.0) {
                Hit sh = intersect_scene(vadd(pos, vmul(n, RAY_EPS)), ldir);
                if (!sh.ok || sh.mat == 3 || sh.t >= dist - 2.0 * RAY_EPS) {
                    gsum += (cos_s * cos_l * sub_area) / (PI_VAL * d2);
                }
            }
        }
    }
    return gsum;
}

static double trace_band(
    const PhotonMap *pm,
    const KdTree *kd,
    Vec3 ro,
    Vec3 rd,
    int band,
    int depth,
    int64_t *nodes_visited,
    int64_t *hits_found
) {
    if (depth >= MAX_CAM_DEPTH) return 0.0;
    Hit h = intersect_scene(ro, rd);
    if (!h.ok) return 0.0;
    if (h.mat == 3) return SPEC_EMIT[band];
    Vec3 p = vadd(ro, vmul(rd, h.t));
    if (h.mat == 4) {
        double ior = glass_ior(band);
        double dn = vdot(rd, h.n);
        int entering = dn < 0.0;
        Vec3 nf = entering ? h.n : vmul(h.n, -1.0);
        double cos_i = entering ? -dn : dn;
        double eta_i = entering ? 1.0 : ior;
        double eta_t = entering ? ior : 1.0;
        double eta = eta_i / eta_t;
        double sin2_t = eta * eta * (1.0 - cos_i * cos_i);
        double att = SPEC_GLASS[band];
        Vec3 rdir = vnorm(vsub(rd, vmul(nf, 2.0 * vdot(rd, nf))));
        if (sin2_t >= 1.0) {
            return att * trace_band(pm, kd, vadd(p, vmul(nf, RAY_EPS)), rdir, band, depth + 1, nodes_visited, hits_found);
        }
        double cos_t = sqrt(1.0 - sin2_t);
        double fr = fresnel_dielectric(cos_i, eta_i, eta_t, cos_t);
        Vec3 tdir = vnorm(vadd(vmul(rd, eta), vmul(nf, eta * cos_i - cos_t)));
        double l_refl = trace_band(pm, kd, vadd(p, vmul(nf, RAY_EPS)), rdir, band, depth + 1, nodes_visited, hits_found);
        double l_refr = trace_band(pm, kd, vsub(p, vmul(nf, RAY_EPS)), tdir, band, depth + 1, nodes_visited, hits_found);
        return att * (fr * l_refl + (1.0 - fr) * l_refr);
    }
    if (h.mat == 5) {
        Vec3 nf = vdot(rd, h.n) < 0.0 ? h.n : vmul(h.n, -1.0);
        Vec3 rdir = vnorm(vsub(rd, vmul(nf, 2.0 * vdot(rd, nf))));
        return SPEC_METAL[band] * trace_band(pm, kd, vadd(p, vmul(nf, RAY_EPS)), rdir, band, depth + 1, nodes_visited, hits_found);
    }
    Vec3 nf = vdot(rd, h.n) < 0.0 ? h.n : vmul(h.n, -1.0);
    double gdir = direct_geom_factor(p, nf);
    double l_dir = gdir * SPEC_EMIT[band] * mat_spec(h.mat, band);
    double l_ind = gather_photons_band(pm, kd, p, nf, h.mat, band, nodes_visited, hits_found);
    return l_dir + l_ind;
}

static void trace_pixel_spectrum(
    const PhotonMap *pm,
    const KdTree *kd,
    Vec3 ro,
    Vec3 rd,
    double spec[N_BANDS],
    int64_t *nodes_visited,
    int64_t *hits_found
) {
    for (int w = 0; w < N_BANDS; w++) spec[w] = 0.0;
    double thru[N_BANDS];
    for (int w = 0; w < N_BANDS; w++) thru[w] = 1.0;

    for (int d = 0; d < MAX_CAM_DEPTH; d++) {
        Hit h = intersect_scene(ro, rd);
        if (!h.ok) return;
        if (h.mat == 3) {
            for (int w = 0; w < N_BANDS; w++) spec[w] += thru[w] * SPEC_EMIT[w];
            return;
        }
        Vec3 p = vadd(ro, vmul(rd, h.t));
        if (h.mat == 4) {
            for (int w = 0; w < N_BANDS; w++) {
                spec[w] += thru[w] * trace_band(pm, kd, ro, rd, w, d, nodes_visited, hits_found);
            }
            return;
        }
        if (h.mat == 5) {
            Vec3 nf = vdot(rd, h.n) < 0.0 ? h.n : vmul(h.n, -1.0);
            rd = vnorm(vsub(rd, vmul(nf, 2.0 * vdot(rd, nf))));
            ro = vadd(p, vmul(nf, RAY_EPS));
            for (int w = 0; w < N_BANDS; w++) thru[w] *= SPEC_METAL[w];
            continue;
        }
        Vec3 nf = vdot(rd, h.n) < 0.0 ? h.n : vmul(h.n, -1.0);
        double gdir = direct_geom_factor(p, nf);
        double gath[N_BANDS] = {0.0};
        gather_photons_all(pm, kd, p, nf, h.mat, gath, nodes_visited, hits_found);
        for (int w = 0; w < N_BANDS; w++) {
            double l_dir = gdir * SPEC_EMIT[w] * mat_spec(h.mat, w);
            spec[w] += thru[w] * (l_dir + gath[w]);
        }
        return;
    }
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int i = 0; i < 4; i++) {
        h ^= (uint64_t)((v >> (i * 8)) & 255u);
        h *= 1099511628211ULL;
    }
    return h;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }
    int n_photons = 32000 * scale;
    Pcg rng = {0x853c49e6u, 0x748fea9bu, 0xda3e39cbu};
    PhotonMap pm = {0};
    trace_photons(&pm, n_photons, &rng);
    KdTree kd = build_kdtree(&pm);

    int64_t nodes_visited = 0;
    int64_t hits_found = 0;
    double sum_x = 0.0, sum_y = 0.0, sum_z = 0.0;
    double sum_r = 0.0, sum_g = 0.0, sum_b = 0.0;
    uint64_t hash = 14695981039346656037ULL;

    Vec3 cam_o = v3(0.0, 1.0, 1.85);
    double inv_cie_y = 1.0 / CIE_Y_SUM;

    for (int iy = 0; iy < IMG_H; iy++) {
        double ndc_y = 1.0 - 2.0 * (((double)iy + 0.5) / (double)IMG_H);
        for (int ix = 0; ix < IMG_W; ix++) {
            double ndc_x = 2.0 * (((double)ix + 0.5) / (double)IMG_W) - 1.0;
            Vec3 rd = vnorm(v3(ndc_x * 0.50, ndc_y * 0.50, -1.0));
            double spec[N_BANDS];
            trace_pixel_spectrum(&pm, &kd, cam_o, rd, spec, &nodes_visited, &hits_found);

            double cx = 0.0, cy = 0.0, cz = 0.0;
            for (int w = 0; w < N_BANDS; w++) {
                cx += spec[w] * CIE_X[w];
                cy += spec[w] * CIE_Y[w];
                cz += spec[w] * CIE_Z[w];
            }
            cx *= inv_cie_y;
            cy *= inv_cie_y;
            cz *= inv_cie_y;

            double lr = clamp_d(3.2404542 * cx - 1.5371385 * cy - 0.4985314 * cz, 0.0, 1.0e9);
            double lg = clamp_d(-0.9692660 * cx + 1.8760108 * cy + 0.0415560 * cz, 0.0, 1.0e9);
            double lb = clamp_d(0.0556434 * cx - 0.2040259 * cy + 1.0572252 * cz, 0.0, 1.0e9);
            double tr = lr / (1.0 + lr);
            double tg = lg / (1.0 + lg);
            double tb = lb / (1.0 + lb);

            sum_x += cx; sum_y += cy; sum_z += cz;
            sum_r += tr; sum_g += tg; sum_b += tb;

            hash = fnv_u32(hash, (uint32_t)round_i64(tr * 65535.0));
            hash = fnv_u32(hash, (uint32_t)round_i64(tg * 65535.0));
            hash = fnv_u32(hash, (uint32_t)round_i64(tb * 65535.0));
        }
    }

    double inv_pix = 1.0 / (double)(IMG_W * IMG_H);
    printf("render_spectral_photon_map scale=%d img=%dx%d bands=%d emitted=%d\n",
           scale, IMG_W, IMG_H, N_BANDS, n_photons);
    printf("photons stored=%d caustic=%d refr=%d refl=%d tir=%d kd_nodes=%lld gather_hits=%lld\n",
           pm.count, pm.caustic_count, pm.refractions, pm.reflections, pm.tir_count,
           (long long)nodes_visited, (long long)hits_found);
    printf("cie mean_x_e6=%lld mean_y_e6=%lld mean_z_e6=%lld rgb mean_r_e6=%lld mean_g_e6=%lld mean_b_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(sum_x * inv_pix * 1.0e6),
           (long long)round_i64(sum_y * inv_pix * 1.0e6),
           (long long)round_i64(sum_z * inv_pix * 1.0e6),
           (long long)round_i64(sum_r * inv_pix * 1.0e6),
           (long long)round_i64(sum_g * inv_pix * 1.0e6),
           (long long)round_i64(sum_b * inv_pix * 1.0e6),
           (unsigned long long)hash);

    free(pm.px); free(pm.py); free(pm.pz);
    free(pm.dx); free(pm.dy); free(pm.dz);
    free(pm.pw); free(pm.band);
    free(kd.left); free(kd.right); free(kd.axis); free(kd.pidx);
    return 0;
}
