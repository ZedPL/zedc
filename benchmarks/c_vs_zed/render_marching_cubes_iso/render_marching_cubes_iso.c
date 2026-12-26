/*
 * 3D Marching Cubes scalar-field isosurface triangle extraction + vertex normal
 * accumulation benchmark (C99 reference implementation).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - Composite 3D scalar field: 12 LCG-seeded metaballs + smooth toroidal shell
 *     + triply-periodic Schwarz-P harmonic modulation (polynomial trig).
 *   - Watertight 256-case Marching Cubes lookup table built from cube face loops.
 *   - Sliding 2-slice scalar cache + canonical grid-edge vertex deduplication
 *     (exact topological sharing across adjacent voxels, zero quantization drift).
 *   - Pass A: triangle extraction into indexed SoA vertex/triangle buffers.
 *   - Pass B: area-weighted vertex normal accumulation + area & signed volume.
 *   - Pass C: vertex normal normalization, flat-vs-smooth coherence, FNV-1a 64-bit.
 */


#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_N 32
#define GRID_P 33
#define SLICE_LEN 1089
#define BASE_PASSES 4
#define NUM_BLOBS 12
#define DOMAIN_MIN (-2.4)
#define VOXEL_H (4.8 / 32.0)
#define U32_MASK 4294967295LL
#define FNV_INIT_HI 3421674724LL
#define FNV_INIT_LO 2216829733LL

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    double cx[NUM_BLOBS];
    double cy[NUM_BLOBS];
    double cz[NUM_BLOBS];
    double rad[NUM_BLOBS];
    double wt[NUM_BLOBS];
} SceneBlobs;

typedef struct {
    double *data;
    size_t len;
    size_t cap;
} F64Vec;

typedef struct {
    int64_t *data;
    size_t len;
    size_t cap;
} I64Vec;

typedef struct {
    F64Vec vx;
    F64Vec vy;
    F64Vec vz;
    I64Vec t0;
    I64Vec t1;
    I64Vec t2;
    int64_t active_cells;
    int64_t edge_hits;
} MeshBuf;

typedef struct {
    int64_t active_cells;
    int64_t verts;
    int64_t tris;
    int64_t edge_hits;
    double area;
    double vol;
    double align;
    Hash64 h;
} TotalMetrics;

static void f64vec_push(F64Vec *v, double val) {
    if (v->len == v->cap) {
        size_t ncap = v->cap == 0 ? 1024 : v->cap * 2;
        double *nd = (double *)realloc(v->data, ncap * sizeof(double));
        if (!nd) {
            exit(1);
        }
        v->data = nd;
        v->cap = ncap;
    }
    v->data[v->len++] = val;
}

static void i64vec_push(I64Vec *v, int64_t val) {
    if (v->len == v->cap) {
        size_t ncap = v->cap == 0 ? 1024 : v->cap * 2;
        int64_t *nd = (int64_t *)realloc(v->data, ncap * sizeof(int64_t));
        if (!nd) {
            exit(1);
        }
        v->data = nd;
        v->cap = ncap;
    }
    v->data[v->len++] = val;
}

static double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static double clamp_d(double x, double lo, double hi) {
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

static int64_t round_i64(double v) {
    double adj = v >= 0.0 ? (v + 0.5) : (v - 0.5);
    return (int64_t)adj;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1664525LL + 1013904223LL) & U32_MASK;
}

static double rand_u01(int64_t s) {
    return (double)(s >> 8) * (1.0 / 16777216.0);
}

static Hash64 fnv64_byte(Hash64 h, int64_t b) {
    int64_t xlo = h.lo ^ (b & 255LL);
    int64_t plo = xlo * 435LL;
    int64_t nhi = (h.hi * 435LL + (xlo & 16777215LL) * 256LL + (plo >> 32)) & U32_MASK;
    Hash64 out;
    out.hi = nhi;
    out.lo = plo & U32_MASK;
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (int64_t)((uv >> (k * 8)) & 255ULL));
    }
    return h;
}

static double poly_sin(double x_in) {
    const double pi = 3.14159265358979323846;
    const double hp = 1.57079632679489661923;
    const double tau = 6.28318530717958647692;
    double x = x_in;
    while (x > pi || x < 0.0 - pi) {
        x = x > pi ? (x - tau) : (x + tau);
    }
    double xf = x > hp ? (pi - x) : (x < 0.0 - hp ? (0.0 - pi - x) : x);
    double sq = xf * xf;
    double p1 = 0.0000027557319223985893 + sq * (0.0 - 0.00000002505210838544172);
    double p3 = 0.008333333333333333 + sq * (0.0 - 0.0001984126984126984 + sq * p1);
    return xf * (1.0 + sq * (0.0 - 0.16666666666666666 + sq * p3));
}

static double poly_cos(double x) {
    return poly_sin(x + 1.57079632679489661923);
}

static Vec3 v3(double x, double y, double z) {
    Vec3 r;
    r.x = x;
    r.y = y;
    r.z = z;
    return r;
}

static double vdot(Vec3 a, Vec3 b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

static Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}

static Vec3 vnorm(Vec3 a) {
    double l = sqrt(vdot(a, a));
    if (l <= 1.0e-12) {
        return v3(0.0, 1.0, 0.0);
    }
    double inv = 1.0 / l;
    return v3(a.x * inv, a.y * inv, a.z * inv);
}

static SceneBlobs init_scene_blobs(int64_t seed) {
    SceneBlobs sb;
    int64_t s = seed & U32_MASK;
    for (int i = 0; i < NUM_BLOBS; i++) {
        s = lcg_next(s);
        sb.cx[i] = (rand_u01(s) * 2.0 - 1.0) * 1.15;
        s = lcg_next(s);
        sb.cy[i] = (rand_u01(s) * 2.0 - 1.0) * 1.15;
        s = lcg_next(s);
        sb.cz[i] = (rand_u01(s) * 2.0 - 1.0) * 1.15;
        s = lcg_next(s);
        sb.rad[i] = 0.52 + rand_u01(s) * 0.42;
        s = lcg_next(s);
        sb.wt[i] = 0.75 + rand_u01(s) * 0.55;
    }
    return sb;
}

static double eval_scalar_field(const SceneBlobs *sb, double x, double y, double z, double phase) {
    double meta = 0.0;
    for (int i = 0; i < NUM_BLOBS; i++) {
        double dx = x - sb->cx[i];
        double dy = y - sb->cy[i];
        double dz = z - sb->cz[i];
        double r2 = dx * dx + dy * dy + dz * dz;
        double rr = sb->rad[i] * sb->rad[i];
        meta += sb->wt[i] * rr / (r2 + 0.14);
    }
    double rho = sqrt(x * x + z * z);
    double td = (rho - 1.08) * (rho - 1.08) + y * y;
    double torus = 0.34 / (td + 0.18);
    double wx = 2.6 * x + phase;
    double wy = 2.6 * y - phase * 0.5;
    double wz = 2.6 * z + phase * 0.35;
    double schwarz = poly_cos(wx) + poly_cos(wy) + poly_cos(wz);
    double bound = 0.18 * (x * x + y * y + z * z);
    return meta + torus + 0.16 * schwarz - bound - 1.85;
}

static void build_face_nxt(int mask, const int *fc, const int *fe, int *nxt) {
    for (int i = 0; i < 12; i++) {
        nxt[i] = -1;
    }
    for (int fi = 0; fi < 6; fi++) {
        int bs[4];
        int fes[4];
        for (int k = 0; k < 4; k++) {
            bs[k] = (mask >> fc[fi * 4 + k]) & 1;
            fes[k] = fe[fi * 4 + k];
        }
        int ne = 0;
        int e_idx = 0;
        int x_idx = 0;
        for (int k = 0; k < 4; k++) {
            int bk = bs[k];
            int bkn = bs[(k + 1) & 3];
            if (bk == 0 && bkn == 1) {
                ne++;
                e_idx = k;
            }
            if (bk == 1 && bkn == 0) {
                x_idx = k;
            }
        }
        if (ne == 1) {
            nxt[fes[e_idx]] = fes[x_idx];
        } else if (ne == 2) {
            for (int k = 0; k < 4; k++) {
                if (bs[k] == 1) {
                    nxt[fes[(k + 3) & 3]] = fes[k];
                }
            }
        }
    }
}

static int find_cycle_pivot(const int *cyc, int clen, const int *efm) {
    if (clen < 4) {
        return 0;
    }
    for (int r = 0; r < clen; r++) {
        int mr = efm[cyc[r]];
        int good = 1;
        for (int k = 0; k < clen - 3 && good == 1; k++) {
            int mk = efm[cyc[(r + k + 2) % clen]];
            if ((mr & mk) != 0) {
                good = 0;
            }
        }
        if (good == 1) {
            return r;
        }
    }
    return 0;
}

static void build_mc_table(int *tbl) {
    static const int fc[24] = {
        0, 3, 2, 1, 4, 5, 6, 7, 0, 1, 5, 4,
        2, 3, 7, 6, 0, 4, 7, 3, 1, 2, 6, 5
    };
    static const int fe[24] = {
        3, 2, 1, 0, 4, 5, 6, 7, 0, 9, 4, 8,
        2, 11, 6, 10, 8, 7, 11, 3, 1, 10, 5, 9
    };
    static const int efm[12] = {5, 33, 9, 17, 6, 34, 10, 18, 20, 36, 40, 24};
    for (int i = 0; i < 4096; i++) {
        tbl[i] = -1;
    }
    int nxt[12];
    int vis[12];
    int cyc[12];
    for (int mask = 0; mask < 256; mask++) {
        build_face_nxt(mask, fc, fe, nxt);
        for (int i = 0; i < 12; i++) {
            vis[i] = 0;
        }
        int pos = mask * 16;
        for (int e0 = 0; e0 < 12; e0++) {
            if (nxt[e0] != -1 && vis[e0] == 0) {
                int clen = 0;
                int cur = e0;
                while (vis[cur] == 0) {
                    vis[cur] = 1;
                    cyc[clen++] = cur;
                    cur = nxt[cur];
                }
                int piv = find_cycle_pivot(cyc, clen, efm);
                for (int k = 0; k < clen - 2; k++) {
                    tbl[pos] = cyc[piv];
                    tbl[pos + 1] = cyc[(piv + k + 1) % clen];
                    tbl[pos + 2] = cyc[(piv + k + 2) % clen];
                    pos += 3;
                }
            }
        }
    }
}

static void eval_slice(const SceneBlobs *sb, int gz, double phase, double *out) {
    double wz = DOMAIN_MIN + (double)gz * VOXEL_H;
    for (int gy = 0; gy < GRID_P; gy++) {
        double wy = DOMAIN_MIN + (double)gy * VOXEL_H;
        int row = gy * GRID_P;
        for (int gx = 0; gx < GRID_P; gx++) {
            double wx = DOMAIN_MIN + (double)gx * VOXEL_H;
            out[row + gx] = eval_scalar_field(sb, wx, wy, wz, phase);
        }
    }
}

static int edge_c0(int e) {
    return e < 8 ? e : e - 8;
}

static int edge_c1(int e) {
    if (e == 3) {
        return 0;
    }
    if (e == 7) {
        return 4;
    }
    return e < 8 ? e + 1 : e - 4;
}

static double corner_val(int c, int cx, int cy, const double *s0, const double *s1) {
    int dx = (c == 1 || c == 2 || c == 5 || c == 6) ? 1 : 0;
    int dy = (c == 2 || c == 3 || c == 6 || c == 7) ? 1 : 0;
    int idx = (cy + dy) * GRID_P + (cx + dx);
    return c < 4 ? s0[idx] : s1[idx];
}

static Vec3 corner_pos(int c, int cx, int cy, int cz) {
    int dx = (c == 1 || c == 2 || c == 5 || c == 6) ? 1 : 0;
    int dy = (c == 2 || c == 3 || c == 6 || c == 7) ? 1 : 0;
    int dz = c >= 4 ? 1 : 0;
    return v3(
        DOMAIN_MIN + (double)(cx + dx) * VOXEL_H,
        DOMAIN_MIN + (double)(cy + dy) * VOXEL_H,
        DOMAIN_MIN + (double)(cz + dz) * VOXEL_H
    );
}

static Vec3 interp_edge(
    int e,
    int cx,
    int cy,
    int cz,
    const double *s0,
    const double *s1,
    double iso
) {
    int c0 = edge_c0(e);
    int c1 = edge_c1(e);
    double v0 = corner_val(c0, cx, cy, s0, s1);
    double v1 = corner_val(c1, cx, cy, s0, s1);
    double dv = v1 - v0;
    double t = fabs_d(dv) < 1.0e-12 ? 0.5 : clamp_d((iso - v0) / dv, 0.0, 1.0);
    Vec3 p0 = corner_pos(c0, cx, cy, cz);
    Vec3 p1 = corner_pos(c1, cx, cy, cz);
    return v3(p0.x + (p1.x - p0.x) * t, p0.y + (p1.y - p0.y) * t, p0.z + (p1.z - p0.z) * t);
}

static int64_t get_or_create_edge_vert(
    int e,
    int cx,
    int cy,
    int cz,
    const double *s0,
    const double *s1,
    double iso,
    int64_t *ex0,
    int64_t *ey0,
    int64_t *ex1,
    int64_t *ey1,
    int64_t *ez,
    MeshBuf *mb
) {
    int64_t *slot = NULL;
    if (e == 0) {
        slot = &ex0[cy * GRID_P + cx];
    } else if (e == 1) {
        slot = &ey0[cy * GRID_P + (cx + 1)];
    } else if (e == 2) {
        slot = &ex0[(cy + 1) * GRID_P + cx];
    } else if (e == 3) {
        slot = &ey0[cy * GRID_P + cx];
    } else if (e == 4) {
        slot = &ex1[cy * GRID_P + cx];
    } else if (e == 5) {
        slot = &ey1[cy * GRID_P + (cx + 1)];
    } else if (e == 6) {
        slot = &ex1[(cy + 1) * GRID_P + cx];
    } else if (e == 7) {
        slot = &ey1[cy * GRID_P + cx];
    } else if (e == 8) {
        slot = &ez[cy * GRID_P + cx];
    } else if (e == 9) {
        slot = &ez[cy * GRID_P + (cx + 1)];
    } else if (e == 10) {
        slot = &ez[(cy + 1) * GRID_P + (cx + 1)];
    } else {
        slot = &ez[(cy + 1) * GRID_P + cx];
    }
    if (*slot >= 0) {
        mb->edge_hits++;
        return *slot;
    }
    Vec3 p = interp_edge(e, cx, cy, cz, s0, s1, iso);
    int64_t vid = (int64_t)mb->vx.len;
    f64vec_push(&mb->vx, p.x);
    f64vec_push(&mb->vy, p.y);
    f64vec_push(&mb->vz, p.z);
    *slot = vid;
    return vid;
}

static TotalMetrics run_pass(
    const SceneBlobs *sb,
    const int *tri_table,
    double iso,
    double phase,
    TotalMetrics tot
) {
    double s_buf0[SLICE_LEN];
    double s_buf1[SLICE_LEN];
    int64_t ex_buf0[SLICE_LEN];
    int64_t ey_buf0[SLICE_LEN];
    int64_t ex_buf1[SLICE_LEN];
    int64_t ey_buf1[SLICE_LEN];
    int64_t ez_buf[SLICE_LEN];

    double *s0 = s_buf0;
    double *s1 = s_buf1;
    int64_t *ex0 = ex_buf0;
    int64_t *ey0 = ey_buf0;
    int64_t *ex1 = ex_buf1;
    int64_t *ey1 = ey_buf1;

    eval_slice(sb, 0, phase, s0);
    for (int i = 0; i < SLICE_LEN; i++) {
        ex0[i] = -1;
        ey0[i] = -1;
    }

    MeshBuf mb;
    memset(&mb, 0, sizeof(mb));

    for (int cz = 0; cz < GRID_N; cz++) {
        eval_slice(sb, cz + 1, phase, s1);
        for (int i = 0; i < SLICE_LEN; i++) {
            ex1[i] = -1;
            ey1[i] = -1;
            ez_buf[i] = -1;
        }
        for (int cy = 0; cy < GRID_N; cy++) {
            int r0 = cy * GRID_P;
            int r1 = (cy + 1) * GRID_P;
            for (int cx = 0; cx < GRID_N; cx++) {
                int mask = 0;
                if (s0[r0 + cx] < iso) mask |= 1;
                if (s0[r0 + cx + 1] < iso) mask |= 2;
                if (s0[r1 + cx + 1] < iso) mask |= 4;
                if (s0[r1 + cx] < iso) mask |= 8;
                if (s1[r0 + cx] < iso) mask |= 16;
                if (s1[r0 + cx + 1] < iso) mask |= 32;
                if (s1[r1 + cx + 1] < iso) mask |= 64;
                if (s1[r1 + cx] < iso) mask |= 128;
                if (mask != 0 && mask != 255) {
                    mb.active_cells++;
                    int base = mask * 16;
                    for (int ti = 0; ti < 5; ti++) {
                        int e0 = tri_table[base + ti * 3];
                        if (e0 < 0) {
                            break;
                        }
                        int e1 = tri_table[base + ti * 3 + 1];
                        int e2 = tri_table[base + ti * 3 + 2];
                        int64_t v0 = get_or_create_edge_vert(
                            e0, cx, cy, cz, s0, s1, iso, ex0, ey0, ex1, ey1, ez_buf, &mb
                        );
                        int64_t v1 = get_or_create_edge_vert(
                            e1, cx, cy, cz, s0, s1, iso, ex0, ey0, ex1, ey1, ez_buf, &mb
                        );
                        int64_t v2 = get_or_create_edge_vert(
                            e2, cx, cy, cz, s0, s1, iso, ex0, ey0, ex1, ey1, ez_buf, &mb
                        );
                        i64vec_push(&mb.t0, v0);
                        i64vec_push(&mb.t1, v1);
                        i64vec_push(&mb.t2, v2);
                    }
                }
            }
        }
        double *ts = s0;
        s0 = s1;
        s1 = ts;
        int64_t *tx = ex0;
        ex0 = ex1;
        ex1 = tx;
        int64_t *ty = ey0;
        ey0 = ey1;
        ey1 = ty;
    }

    size_t n_verts = mb.vx.len;
    size_t n_tris = mb.t0.len;
    double *vnx = (double *)calloc(n_verts > 0 ? n_verts : 1, sizeof(double));
    double *vny = (double *)calloc(n_verts > 0 ? n_verts : 1, sizeof(double));
    double *vnz = (double *)calloc(n_verts > 0 ? n_verts : 1, sizeof(double));
    double *fnx = (double *)calloc(n_tris > 0 ? n_tris : 1, sizeof(double));
    double *fny = (double *)calloc(n_tris > 0 ? n_tris : 1, sizeof(double));
    double *fnz = (double *)calloc(n_tris > 0 ? n_tris : 1, sizeof(double));
    if (!vnx || !vny || !vnz || !fnx || !fny || !fnz) {
        exit(1);
    }

    double area = 0.0;
    double vol = 0.0;
    for (size_t t = 0; t < n_tris; t++) {
        int64_t i0 = mb.t0.data[t];
        int64_t i1 = mb.t1.data[t];
        int64_t i2 = mb.t2.data[t];
        Vec3 p0 = v3(mb.vx.data[i0], mb.vy.data[i0], mb.vz.data[i0]);
        Vec3 p1 = v3(mb.vx.data[i1], mb.vy.data[i1], mb.vz.data[i1]);
        Vec3 p2 = v3(mb.vx.data[i2], mb.vy.data[i2], mb.vz.data[i2]);
        Vec3 u = v3(p1.x - p0.x, p1.y - p0.y, p1.z - p0.z);
        Vec3 w = v3(p2.x - p0.x, p2.y - p0.y, p2.z - p0.z);
        Vec3 cr = vcross(u, w);
        double clen = sqrt(vdot(cr, cr));
        area += 0.5 * clen;
        vol += vdot(p0, vcross(p1, p2)) * (1.0 / 6.0);
        Vec3 nf = vnorm(cr);
        fnx[t] = nf.x;
        fny[t] = nf.y;
        fnz[t] = nf.z;
        vnx[i0] += cr.x;
        vny[i0] += cr.y;
        vnz[i0] += cr.z;
        vnx[i1] += cr.x;
        vny[i1] += cr.y;
        vnz[i1] += cr.z;
        vnx[i2] += cr.x;
        vny[i2] += cr.y;
        vnz[i2] += cr.z;
    }

    Hash64 h = tot.h;
    for (size_t v = 0; v < n_verts; v++) {
        Vec3 sn = vnorm(v3(vnx[v], vny[v], vnz[v]));
        vnx[v] = sn.x;
        vny[v] = sn.y;
        vnz[v] = sn.z;
        h = fnv64_i64(h, round_i64(mb.vx.data[v] * 1000.0));
        h = fnv64_i64(h, round_i64(mb.vy.data[v] * 1000.0));
        h = fnv64_i64(h, round_i64(mb.vz.data[v] * 1000.0));
        h = fnv64_i64(h, round_i64(sn.x * 1000.0));
        h = fnv64_i64(h, round_i64(sn.y * 1000.0));
        h = fnv64_i64(h, round_i64(sn.z * 1000.0));
    }

    double align = 0.0;
    for (size_t t = 0; t < n_tris; t++) {
        int64_t i0 = mb.t0.data[t];
        int64_t i1 = mb.t1.data[t];
        int64_t i2 = mb.t2.data[t];
        Vec3 avg_sn = vnorm(
            v3(vnx[i0] + vnx[i1] + vnx[i2], vny[i0] + vny[i1] + vny[i2], vnz[i0] + vnz[i1] + vnz[i2])
        );
        Vec3 nf = v3(fnx[t], fny[t], fnz[t]);
        double al = vdot(nf, avg_sn);
        align += al;
        h = fnv64_i64(h, i0);
        h = fnv64_i64(h, i1);
        h = fnv64_i64(h, i2);
        h = fnv64_i64(h, round_i64(al * 10000.0));
    }

    free(mb.vx.data);
    free(mb.vy.data);
    free(mb.vz.data);
    free(mb.t0.data);
    free(mb.t1.data);
    free(mb.t2.data);
    free(vnx);
    free(vny);
    free(vnz);
    free(fnx);
    free(fny);
    free(fnz);

    tot.active_cells += mb.active_cells;
    tot.verts += (int64_t)n_verts;
    tot.tris += (int64_t)n_tris;
    tot.edge_hits += mb.edge_hits;
    tot.area += area;
    tot.vol += vol;
    tot.align += align;
    tot.h = h;
    return tot;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 1;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) {
            return 1;
        }
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t sc = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            sc = parse_pos_int(argv[i + 1]);
        } else if (i == 1 && strcmp(argv[i], "--scale") != 0) {
            sc = parse_pos_int(argv[i]);
        }
    }
    return sc;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t passes = BASE_PASSES * scale;
    SceneBlobs sb = init_scene_blobs(19349663LL);
    int tri_table[4096];
    build_mc_table(tri_table);

    TotalMetrics tot;
    memset(&tot, 0, sizeof(tot));
    tot.h.hi = FNV_INIT_HI;
    tot.h.lo = FNV_INIT_LO;

    for (int64_t p = 0; p < passes; p++) {
        double iso = -0.15 + 0.08 * (double)p;
        double phase = 0.27 * (double)p;
        tot = run_pass(&sb, tri_table, iso, phase, tot);
    }

    int64_t area_e4 = round_i64(tot.area * 1.0e4);
    int64_t vol_e4 = round_i64(tot.vol * 1.0e4);
    int64_t align_e6 = tot.tris > 0 ? round_i64(tot.align / (double)tot.tris * 1.0e6) : 0;

    printf(
        "render_marching_cubes_iso scale=%lld grid=%dx%dx%d passes=%lld\n"
        "result active_cells=%lld verts=%lld tris=%lld edge_hits=%lld "
        "area_e4=%lld vol_e4=%lld align_e6=%lld fnv64=%08llx%08llx\n",
        (long long)scale,
        GRID_N,
        GRID_N,
        GRID_N,
        (long long)passes,
        (long long)tot.active_cells,
        (long long)tot.verts,
        (long long)tot.tris,
        (long long)tot.edge_hits,
        (long long)area_e4,
        (long long)vol_e4,
        (long long)align_e6,
        (unsigned long long)(uint32_t)tot.h.hi,
        (unsigned long long)(uint32_t)tot.h.lo
    );
    return 0;
}
