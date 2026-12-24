/*
 * SAH Binned BVH Builder + Moller-Trumbore Ray-Triangle Intersection Benchmark (C99).
 *
 * Procedural 1,024-triangle mesh (level-2 subdivided icosphere: 320 tris + 22x16 torus: 704 tris),
 * 8-bin Surface Area Heuristic (SAH) BVH construction, iterative stack-based slab-AABB traversal
 * with near-child-first ordering, and deterministic 64-bit FNV-1a checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_TRIS 1024
#define MAX_NODES 2048
#define LEAF_MAX 4
#define SAH_BINS 8
#define STACK_CAP 64
#define BASE_RAYS 4096
#define RAY_GRID_W 64

static const double PI = 3.14159265358979323846;
static const double HUGE_T = 1.0e30;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    double v0x[N_TRIS], v0y[N_TRIS], v0z[N_TRIS];
    double e1x[N_TRIS], e1y[N_TRIS], e1z[N_TRIS];
    double e2x[N_TRIS], e2y[N_TRIS], e2z[N_TRIS];
    double bmnx[N_TRIS], bmny[N_TRIS], bmnz[N_TRIS];
    double bmxx[N_TRIS], bmxy[N_TRIS], bmxz[N_TRIS];
    double cx[N_TRIS], cy[N_TRIS], cz[N_TRIS];
    int count;
} Mesh;

typedef struct {
    double min_x[MAX_NODES], min_y[MAX_NODES], min_z[MAX_NODES];
    double max_x[MAX_NODES], max_y[MAX_NODES], max_z[MAX_NODES];
    int left[MAX_NODES], right[MAX_NODES];
    int start[MAX_NODES], count[MAX_NODES];
    int prim[N_TRIS];
    int node_count;
} Bvh;

typedef struct {
    double ox, oy, oz;
    double dx, dy, dz;
    double idx, idy, idz;
} Ray;

typedef struct {
    int hit_tri;
    double hit_t;
    int nodes_visited;
    int tris_tested;
} TraceRes;

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }

static inline double half_area(double mnx, double mny, double mnz,
                               double mxx, double mxy, double mxz) {
    double dx = mxx - mnx;
    double dy = mxy - mny;
    double dz = mxz - mnz;
    if (dx < 0.0 || dy < 0.0 || dz < 0.0) {
        return 0.0;
    }
    return dx * dy + dy * dz + dz * dx;
}

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 v3_norm(Vec3 a) {
    double len = sqrt(a.x * a.x + a.y * a.y + a.z * a.z);
    if (len <= 1.0e-12) {
        return v3(0.0, 0.0, 0.0);
    }
    double inv = 1.0 / len;
    return v3(a.x * inv, a.y * inv, a.z * inv);
}

static inline Vec3 v3_mid_norm(Vec3 a, Vec3 b) {
    return v3_norm(v3(a.x + b.x, a.y + b.y, a.z + b.z));
}

static inline double safe_inv(double d) {
    if (d >= 0.0 && d < 1.0e-9) {
        return 1.0e9;
    }
    if (d < 0.0 && d > -1.0e-9) {
        return -1.0e9;
    }
    return 1.0 / d;
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline double lcg_unit(int64_t s) {
    return (double)((s >> 6) & 65535LL) / 65536.0;
}

static inline int64_t round_i64(double x) {
    double adj = x >= 0.0 ? x + 0.5 : x - 0.5;
    return (int64_t)adj;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    h ^= (uint64_t)((uint32_t)v);
    h *= FNV64_PRIME;
    return h;
}

static void push_tri(Mesh *m, Vec3 a, Vec3 b, Vec3 c) {
    int i = m->count++;
    m->v0x[i] = a.x;
    m->v0y[i] = a.y;
    m->v0z[i] = a.z;
    m->e1x[i] = b.x - a.x;
    m->e1y[i] = b.y - a.y;
    m->e1z[i] = b.z - a.z;
    m->e2x[i] = c.x - a.x;
    m->e2y[i] = c.y - a.y;
    m->e2z[i] = c.z - a.z;
    double mnx = fmin2(fmin2(a.x, b.x), c.x);
    double mny = fmin2(fmin2(a.y, b.y), c.y);
    double mnz = fmin2(fmin2(a.z, b.z), c.z);
    double mxx = fmax2(fmax2(a.x, b.x), c.x);
    double mxy = fmax2(fmax2(a.y, b.y), c.y);
    double mxz = fmax2(fmax2(a.z, b.z), c.z);
    m->bmnx[i] = mnx;
    m->bmny[i] = mny;
    m->bmnz[i] = mnz;
    m->bmxx[i] = mxx;
    m->bmxy[i] = mxy;
    m->bmxz[i] = mxz;
    m->cx[i] = 0.5 * (mnx + mxx);
    m->cy[i] = 0.5 * (mny + mxy);
    m->cz[i] = 0.5 * (mnz + mxz);
}

static void add_ico_sub1(Mesh *m, Vec3 a, Vec3 b, Vec3 c,
                         double rad, double ox, double oy, double oz) {
    Vec3 ab = v3_mid_norm(a, b);
    Vec3 bc = v3_mid_norm(b, c);
    Vec3 ca = v3_mid_norm(c, a);
    Vec3 sa = v3(a.x * rad + ox, a.y * rad + oy, a.z * rad + oz);
    Vec3 sb = v3(b.x * rad + ox, b.y * rad + oy, b.z * rad + oz);
    Vec3 sc = v3(c.x * rad + ox, c.y * rad + oy, c.z * rad + oz);
    Vec3 sab = v3(ab.x * rad + ox, ab.y * rad + oy, ab.z * rad + oz);
    Vec3 sbc = v3(bc.x * rad + ox, bc.y * rad + oy, bc.z * rad + oz);
    Vec3 sca = v3(ca.x * rad + ox, ca.y * rad + oy, ca.z * rad + oz);
    push_tri(m, sa, sab, sca);
    push_tri(m, sb, sbc, sab);
    push_tri(m, sc, sca, sbc);
    push_tri(m, sab, sbc, sca);
}

static void add_icosphere(Mesh *m) {
    double phi = 0.5 * (1.0 + sqrt(5.0));
    Vec3 verts[12] = {
        v3_norm(v3(-1.0,  phi, 0.0)), v3_norm(v3( 1.0,  phi, 0.0)),
        v3_norm(v3(-1.0, -phi, 0.0)), v3_norm(v3( 1.0, -phi, 0.0)),
        v3_norm(v3(0.0, -1.0,  phi)), v3_norm(v3(0.0,  1.0,  phi)),
        v3_norm(v3(0.0, -1.0, -phi)), v3_norm(v3(0.0,  1.0, -phi)),
        v3_norm(v3( phi, 0.0, -1.0)), v3_norm(v3( phi, 0.0,  1.0)),
        v3_norm(v3(-phi, 0.0, -1.0)), v3_norm(v3(-phi, 0.0,  1.0))
    };
    static const int faces[20] = {
        181, 81, 23, 122, 171, 345, 1460, 2978, 2678, 1816,
        916, 834, 806, 872, 905, 1173, 587, 1578, 2151, 2433
    };
    double rad = 1.35;
    double ox = -1.45;
    double oy = -0.15;
    double oz = -4.60;
    for (int f = 0; f < 20; f++) {
        int pk = faces[f];
        Vec3 a = verts[pk >> 8];
        Vec3 b = verts[(pk >> 4) & 15];
        Vec3 c = verts[pk & 15];
        Vec3 ab = v3_mid_norm(a, b);
        Vec3 bc = v3_mid_norm(b, c);
        Vec3 ca = v3_mid_norm(c, a);
        add_ico_sub1(m, a, ab, ca, rad, ox, oy, oz);
        add_ico_sub1(m, b, bc, ab, rad, ox, oy, oz);
        add_ico_sub1(m, c, ca, bc, rad, ox, oy, oz);
        add_ico_sub1(m, ab, bc, ca, rad, ox, oy, oz);
    }
}

static Vec3 torus_pt(int ui, int vi, int u_seg, int v_seg) {
    double u = (2.0 * PI * (double)ui) / (double)u_seg;
    double v = (2.0 * PI * (double)vi) / (double)v_seg;
    double q = 1.25 + 0.45 * cos(v);
    double lx = q * cos(u);
    double ly = q * sin(u);
    double lz = 0.45 * sin(v);
    double cx = cos(0.55);
    double sx = sin(0.55);
    volatile double r1 = ly * cx;
    volatile double r2 = lz * sx;
    double ry = r1 - r2;
    volatile double r3 = ly * sx;
    volatile double r4 = lz * cx;
    double rz = r3 + r4;
    double cy = cos(-0.35);
    double sy = sin(-0.35);
    volatile double f1 = lx * cy;
    volatile double f2 = rz * sy;
    double fx = f1 + f2;
    volatile double f3 = -lx * sy;
    volatile double f4 = rz * cy;
    double fz = f3 + f4;
    return v3(fx + 1.35, ry - 0.05, fz - 4.90);
}

static void add_torus(Mesh *m) {
    int u_seg = 22;
    int v_seg = 16;
    for (int ui = 0; ui < u_seg; ui++) {
        int u2 = (ui + 1) % u_seg;
        for (int vi = 0; vi < v_seg; vi++) {
            int v2 = (vi + 1) % v_seg;
            Vec3 p00 = torus_pt(ui, vi, u_seg, v_seg);
            Vec3 p10 = torus_pt(u2, vi, u_seg, v_seg);
            Vec3 p11 = torus_pt(u2, v2, u_seg, v_seg);
            Vec3 p01 = torus_pt(ui, v2, u_seg, v_seg);
            push_tri(m, p00, p10, p11);
            push_tri(m, p00, p11, p01);
        }
    }
}

static inline double prim_centroid(const Mesh *m, int p, int axis) {
    if (axis == 0) {
        return m->cx[p];
    }
    if (axis == 1) {
        return m->cy[p];
    }
    return m->cz[p];
}

static inline int bin_index(double c, double cmin, double inv_ext) {
    int b = (int)((c - cmin) * inv_ext * (double)SAH_BINS);
    if (b < 0) {
        return 0;
    }
    if (b >= SAH_BINS) {
        return SAH_BINS - 1;
    }
    return b;
}

static void eval_sah_axis(const Mesh *m, const int *prim, int st_i, int cnt,
                          int axis, double cmin, double cmax,
                          int *best_axis, int *best_bin, double *best_cost,
                          double *best_cmin, double *best_inv_ext) {
    double ext = cmax - cmin;
    if (ext <= 1.0e-9) {
        return;
    }
    double inv_ext = 1.0 / ext;
    int b_cnt[SAH_BINS];
    double b_mnx[SAH_BINS], b_mny[SAH_BINS], b_mnz[SAH_BINS];
    double b_mxx[SAH_BINS], b_mxy[SAH_BINS], b_mxz[SAH_BINS];
    for (int i = 0; i < SAH_BINS; i++) {
        b_cnt[i] = 0;
        b_mnx[i] = HUGE_T;
        b_mny[i] = HUGE_T;
        b_mnz[i] = HUGE_T;
        b_mxx[i] = -HUGE_T;
        b_mxy[i] = -HUGE_T;
        b_mxz[i] = -HUGE_T;
    }
    for (int k = 0; k < cnt; k++) {
        int p = prim[st_i + k];
        int b = bin_index(prim_centroid(m, p, axis), cmin, inv_ext);
        b_cnt[b] += 1;
        b_mnx[b] = fmin2(b_mnx[b], m->bmnx[p]);
        b_mny[b] = fmin2(b_mny[b], m->bmny[p]);
        b_mnz[b] = fmin2(b_mnz[b], m->bmnz[p]);
        b_mxx[b] = fmax2(b_mxx[b], m->bmxx[p]);
        b_mxy[b] = fmax2(b_mxy[b], m->bmxy[p]);
        b_mxz[b] = fmax2(b_mxz[b], m->bmxz[p]);
    }
    double l_area[SAH_BINS - 1];
    int l_cnt[SAH_BINS - 1];
    int ac = 0;
    double amnx = HUGE_T, amny = HUGE_T, amnz = HUGE_T;
    double amxx = -HUGE_T, amxy = -HUGE_T, amxz = -HUGE_T;
    for (int i = 0; i < SAH_BINS - 1; i++) {
        ac += b_cnt[i];
        amnx = fmin2(amnx, b_mnx[i]);
        amny = fmin2(amny, b_mny[i]);
        amnz = fmin2(amnz, b_mnz[i]);
        amxx = fmax2(amxx, b_mxx[i]);
        amxy = fmax2(amxy, b_mxy[i]);
        amxz = fmax2(amxz, b_mxz[i]);
        l_cnt[i] = ac;
        l_area[i] = ac > 0 ? half_area(amnx, amny, amnz, amxx, amxy, amxz) : 0.0;
    }
    ac = 0;
    amnx = HUGE_T;
    amny = HUGE_T;
    amnz = HUGE_T;
    amxx = -HUGE_T;
    amxy = -HUGE_T;
    amxz = -HUGE_T;
    for (int i = SAH_BINS - 1; i >= 1; i--) {
        ac += b_cnt[i];
        amnx = fmin2(amnx, b_mnx[i]);
        amny = fmin2(amny, b_mny[i]);
        amnz = fmin2(amnz, b_mnz[i]);
        amxx = fmax2(amxx, b_mxx[i]);
        amxy = fmax2(amxy, b_mxy[i]);
        amxz = fmax2(amxz, b_mxz[i]);
        int lc = l_cnt[i - 1];
        if (lc > 0 && ac > 0) {
            double ra = half_area(amnx, amny, amnz, amxx, amxy, amxz);
            double cost = (double)lc * l_area[i - 1] + (double)ac * ra;
            if (cost < *best_cost) {
                *best_cost = cost;
                *best_axis = axis;
                *best_bin = i - 1;
                *best_cmin = cmin;
                *best_inv_ext = inv_ext;
            }
        }
    }
}

static int partition_prims(const Mesh *m, int *prim, int st_i, int cnt,
                           int axis, int split_bin, double cmin, double inv_ext) {
    int i = st_i;
    int j = st_i + cnt - 1;
    while (i <= j) {
        int p = prim[i];
        int b = bin_index(prim_centroid(m, p, axis), cmin, inv_ext);
        if (b <= split_bin) {
            i += 1;
        } else {
            int pj = prim[j];
            prim[i] = pj;
            prim[j] = p;
            j -= 1;
        }
    }
    int lcnt = i - st_i;
    if (lcnt <= 0 || lcnt >= cnt) {
        return cnt / 2;
    }
    return lcnt;
}

static void build_bvh(const Mesh *m, Bvh *bvh) {
    for (int i = 0; i < N_TRIS; i++) {
        bvh->prim[i] = i;
    }
    int sn[STACK_CAP], ss[STACK_CAP], sc[STACK_CAP];
    sn[0] = 0;
    ss[0] = 0;
    sc[0] = N_TRIS;
    int sp = 1;
    bvh->node_count = 1;
    while (sp > 0) {
        int top = sp - 1;
        int nid = sn[top];
        int st_i = ss[top];
        int cnt = sc[top];
        double mnx = HUGE_T, mny = HUGE_T, mnz = HUGE_T;
        double mxx = -HUGE_T, mxy = -HUGE_T, mxz = -HUGE_T;
        double cmnx = HUGE_T, cmny = HUGE_T, cmnz = HUGE_T;
        double cmxx = -HUGE_T, cmxy = -HUGE_T, cmxz = -HUGE_T;
        for (int k = 0; k < cnt; k++) {
            int p = bvh->prim[st_i + k];
            mnx = fmin2(mnx, m->bmnx[p]);
            mny = fmin2(mny, m->bmny[p]);
            mnz = fmin2(mnz, m->bmnz[p]);
            mxx = fmax2(mxx, m->bmxx[p]);
            mxy = fmax2(mxy, m->bmxy[p]);
            mxz = fmax2(mxz, m->bmxz[p]);
            cmnx = fmin2(cmnx, m->cx[p]);
            cmny = fmin2(cmny, m->cy[p]);
            cmnz = fmin2(cmnz, m->cz[p]);
            cmxx = fmax2(cmxx, m->cx[p]);
            cmxy = fmax2(cmxy, m->cy[p]);
            cmxz = fmax2(cmxz, m->cz[p]);
        }
        bvh->min_x[nid] = mnx;
        bvh->min_y[nid] = mny;
        bvh->min_z[nid] = mnz;
        bvh->max_x[nid] = mxx;
        bvh->max_y[nid] = mxy;
        bvh->max_z[nid] = mxz;
        if (cnt <= LEAF_MAX || bvh->node_count + 2 > MAX_NODES) {
            bvh->left[nid] = -1;
            bvh->right[nid] = -1;
            bvh->start[nid] = st_i;
            bvh->count[nid] = cnt;
            sp = top;
        } else {
            int best_axis = -1;
            int best_bin = 0;
            double best_cost = HUGE_T;
            double best_cmin = 0.0;
            double best_inv_ext = 0.0;
            eval_sah_axis(m, bvh->prim, st_i, cnt, 0, cmnx, cmxx,
                          &best_axis, &best_bin, &best_cost, &best_cmin, &best_inv_ext);
            eval_sah_axis(m, bvh->prim, st_i, cnt, 1, cmny, cmxy,
                          &best_axis, &best_bin, &best_cost, &best_cmin, &best_inv_ext);
            eval_sah_axis(m, bvh->prim, st_i, cnt, 2, cmnz, cmxz,
                          &best_axis, &best_bin, &best_cost, &best_cmin, &best_inv_ext);
            int lcnt = best_axis >= 0
                ? partition_prims(m, bvh->prim, st_i, cnt, best_axis, best_bin, best_cmin, best_inv_ext)
                : (cnt / 2);
            int lid = bvh->node_count;
            int rid = bvh->node_count + 1;
            bvh->node_count += 2;
            bvh->left[nid] = lid;
            bvh->right[nid] = rid;
            bvh->start[nid] = st_i;
            bvh->count[nid] = 0;
            sn[top] = rid;
            ss[top] = st_i + lcnt;
            sc[top] = cnt - lcnt;
            sn[top + 1] = lid;
            ss[top + 1] = st_i;
            sc[top + 1] = lcnt;
            sp = top + 2;
        }
    }
}

static inline double slab_t(const Bvh *bvh, int nid, Ray r, double best_t) {
    double tx1 = (bvh->min_x[nid] - r.ox) * r.idx;
    double tx2 = (bvh->max_x[nid] - r.ox) * r.idx;
    double ty1 = (bvh->min_y[nid] - r.oy) * r.idy;
    double ty2 = (bvh->max_y[nid] - r.oy) * r.idy;
    double tz1 = (bvh->min_z[nid] - r.oz) * r.idz;
    double tz2 = (bvh->max_z[nid] - r.oz) * r.idz;
    double tmin = fmax2(fmax2(fmin2(tx1, tx2), fmin2(ty1, ty2)), fmin2(tz1, tz2));
    double tmax = fmin2(fmin2(fmax2(tx1, tx2), fmax2(ty1, ty2)), fmax2(tz1, tz2));
    if (tmax >= 1.0e-5 && tmin <= tmax && tmin < best_t) {
        return tmin;
    }
    return HUGE_T;
}

static inline double hit_tri(const Mesh *m, int p, Ray r, double best_t) {
    double e1x = m->e1x[p], e1y = m->e1y[p], e1z = m->e1z[p];
    double e2x = m->e2x[p], e2y = m->e2y[p], e2z = m->e2z[p];
    double px = r.dy * e2z - r.dz * e2y;
    double py = r.dz * e2x - r.dx * e2z;
    double pz = r.dx * e2y - r.dy * e2x;
    double det = e1x * px + e1y * py + e1z * pz;
    if (fabs(det) < 1.0e-9) {
        return -1.0;
    }
    double inv_det = 1.0 / det;
    double tx = r.ox - m->v0x[p];
    double ty = r.oy - m->v0y[p];
    double tz = r.oz - m->v0z[p];
    double u = (tx * px + ty * py + tz * pz) * inv_det;
    if (u < 0.0 || u > 1.0) {
        return -1.0;
    }
    double qx = ty * e1z - tz * e1y;
    double qy = tz * e1x - tx * e1z;
    double qz = tx * e1y - ty * e1x;
    double v = (r.dx * qx + r.dy * qy + r.dz * qz) * inv_det;
    if (v < 0.0 || u + v > 1.0) {
        return -1.0;
    }
    double t = (e2x * qx + e2y * qy + e2z * qz) * inv_det;
    if (t > 1.0e-5 && t < best_t) {
        return t;
    }
    return -1.0;
}

static TraceRes trace_ray(const Mesh *m, const Bvh *bvh, Ray r) {
    TraceRes out = {-1, HUGE_T, 0, 0};
    double root_t = slab_t(bvh, 0, r, HUGE_T);
    if (root_t >= HUGE_T) {
        return out;
    }
    int sn[STACK_CAP];
    double st[STACK_CAP];
    sn[0] = 0;
    st[0] = root_t;
    int sp = 1;
    while (sp > 0) {
        int top = sp - 1;
        int nid = sn[top];
        double nt = st[top];
        sp = top;
        if (nt >= out.hit_t) {
            continue;
        }
        out.nodes_visited += 1;
        int cnt = bvh->count[nid];
        if (cnt > 0) {
            int s0 = bvh->start[nid];
            for (int k = 0; k < cnt; k++) {
                int p = bvh->prim[s0 + k];
                out.tris_tested += 1;
                double th = hit_tri(m, p, r, out.hit_t);
                if (th > 0.0 && th < out.hit_t) {
                    out.hit_t = th;
                    out.hit_tri = p;
                }
            }
        } else {
            int lid = bvh->left[nid];
            int rid = bvh->right[nid];
            double tl = slab_t(bvh, lid, r, out.hit_t);
            double tr = slab_t(bvh, rid, r, out.hit_t);
            int hl = tl < out.hit_t;
            int hr = tr < out.hit_t;
            if (hl && hr) {
                if (tl <= tr) {
                    sn[sp] = rid;
                    st[sp] = tr;
                    sn[sp + 1] = lid;
                    st[sp + 1] = tl;
                } else {
                    sn[sp] = lid;
                    st[sp] = tl;
                    sn[sp + 1] = rid;
                    st[sp + 1] = tr;
                }
                sp += 2;
            } else if (hl) {
                sn[sp] = lid;
                st[sp] = tl;
                sp += 1;
            } else if (hr) {
                sn[sp] = rid;
                st[sp] = tr;
                sp += 1;
            }
        }
    }
    return out;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n_rays = BASE_RAYS * scale;
    int grid_h = RAY_GRID_W * scale;
    Mesh mesh;
    mesh.count = 0;
    add_icosphere(&mesh);
    add_torus(&mesh);
    Bvh bvh;
    build_bvh(&mesh, &bvh);
    int64_t rng = 135792468LL;
    int64_t hit_count = 0;
    int64_t nodes_visited = 0;
    int64_t tris_tested = 0;
    int64_t t_sum_e6 = 0;
    uint64_t h = FNV64_OFFSET;
    for (int k = 0; k < n_rays; k++) {
        int gx = k % RAY_GRID_W;
        int gy = k / RAY_GRID_W;
        int64_t s1 = lcg_next(rng);
        int64_t s2 = lcg_next(s1);
        rng = s2;
        double jx = lcg_unit(s1);
        double jy = lcg_unit(s2);
        double u = (((double)gx + jx) / (double)RAY_GRID_W) * 2.0 - 1.0;
        double v = 1.0 - (((double)gy + jy) / (double)grid_h) * 2.0;
        Vec3 rd = v3_norm(v3(u * 1.45, v * 0.95 - 0.08, -1.80));
        Ray r = {0.0, 0.35, 1.20, rd.x, rd.y, rd.z,
                 safe_inv(rd.x), safe_inv(rd.y), safe_inv(rd.z)};
        TraceRes tr = trace_ray(&mesh, &bvh, r);
        nodes_visited += (int64_t)tr.nodes_visited;
        tris_tested += (int64_t)tr.tris_tested;
        if (tr.hit_tri >= 0) {
            int64_t qt = round_i64(tr.hit_t * 1000000.0);
            hit_count += 1;
            t_sum_e6 += qt;
            h = fnv64_step(fnv64_step(h, (int64_t)tr.hit_tri), qt);
        }
    }
    printf("bvh_raycast scale=%d tris=%d rays=%d bvh_nodes=%d hit_count=%lld "
           "nodes_visited=%lld tris_tested=%lld t_sum_e6=%lld fnv64=%016llx\n",
           scale, mesh.count, n_rays, bvh.node_count,
           (long long)hit_count, (long long)nodes_visited,
           (long long)tris_tested, (long long)t_sum_e6,
           (unsigned long long)h);
    return 0;
}
