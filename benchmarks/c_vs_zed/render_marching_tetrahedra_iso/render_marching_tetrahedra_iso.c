/*
 * 3D Marching Tetrahedra Isosurface Extraction + Spatial Vertex Weld Hash +
 * Flat/Smooth Normal Computation & Mesh Area/Volume Digest (C99 Reference).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - Fixed-seed metaball + rounded-torus + triply-periodic Gyroid + outer bounding SDF
 *   - 6-tetrahedron Kuhn decomposition of each voxel cube (positively oriented)
 *   - 16-case outward-oriented Marching Tetrahedra polygonization (0, 1, or 2 tris/tet)
 *   - Open-addressing spatial vertex weld hash table (quantized 3D coordinates)
 *   - Unit flat normals, area-weighted welded smooth normals, flat-vs-smooth alignment,
 *     total surface area, signed enclosed volume, and split-u32 FNV-1a 64-bit digest.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_N 48
#define GRID_P (GRID_N + 1)
#define SLICE_LEN (GRID_P * GRID_P)
#define BASE_PASSES 5
#define NUM_BLOBS 10

#define DOMAIN_MIN (-2.4)
#define VOXEL_H (4.8 / (double)GRID_N)
#define QUANT_SCALE 10000.0

#define HT_BITS 16
#define HT_CAP (1 << HT_BITS)
#define HT_MASK (HT_CAP - 1)

#define U32_MASK 0xFFFFFFFFULL
#define FNV_INIT_HI 3421674724ULL
#define FNV_INIT_LO 2216829733ULL

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

typedef struct {
    double cx[NUM_BLOBS];
    double cy[NUM_BLOBS];
    double cz[NUM_BLOBS];
    double rad[NUM_BLOBS];
} SceneBlobs;

typedef struct {
    int64_t *ht_qx;
    int64_t *ht_qy;
    int64_t *ht_qz;
    int64_t *ht_vid;

    double *vx;
    double *vy;
    double *vz;
    double *snx;
    double *sny;
    double *snz;
    int64_t n_verts;
    int64_t cap_verts;

    int64_t *t0;
    int64_t *t1;
    int64_t *t2;
    double *fnx;
    double *fny;
    double *fnz;
    int64_t n_tris;
    int64_t cap_tris;

    int64_t active_tets;
    int64_t raw_verts;
    int64_t weld_hits;
    int64_t hash_probes;
} MeshBuf;

typedef struct {
    int64_t active_tets;
    int64_t raw_verts;
    int64_t welded_verts;
    int64_t tris;
    int64_t weld_hits;
    int64_t hash_probes;
    double area;
    double vol;
    double align;
    Hash64 h;
} TotalMetrics;

/* 6 Kuhn tetrahedra partitioning unit cube along diagonal (0,0,0) -> (1,1,1), all det = +1. */
static const int KUHN_TETS[6][4] = {
    {0, 1, 3, 7},
    {0, 3, 2, 7},
    {0, 2, 6, 7},
    {0, 6, 4, 7},
    {0, 4, 5, 7},
    {0, 5, 1, 7}
};

/* Cube corner offsets (bx, by, bz) for corners 0..7. */
static const int CORNER_DX[8] = {0, 1, 0, 1, 0, 1, 0, 1};
static const int CORNER_DY[8] = {0, 0, 1, 1, 0, 0, 1, 1};
static const int CORNER_DZ[8] = {0, 0, 0, 0, 1, 1, 1, 1};

static inline double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline double fmin2(double a, double b) {
    return a < b ? a : b;
}

static inline double fmax2(double a, double b) {
    return a > b ? a : b;
}

static inline double clamp_d(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline int64_t round_i64(double v) {
    double adj = v >= 0.0 ? (v + 0.5) : (v - 0.5);
    return (int64_t)adj;
}

static inline uint64_t lcg_next(uint64_t s) {
    return (s * 1664525ULL + 1013904223ULL) & U32_MASK;
}

static inline double rand_u01(uint64_t s) {
    return (double)(s >> 8) * (1.0 / 16777216.0);
}

static inline Hash64 fnv64_byte(Hash64 h, uint64_t b) {
    uint64_t xlo = h.lo ^ (b & 255ULL);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = (h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & U32_MASK;
    Hash64 out;
    out.hi = nhi;
    out.lo = plo & U32_MASK;
    return out;
}

static inline Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (u >> (k * 8)) & 255ULL);
    }
    return h;
}

static double poly_sin(double x_in) {
    const double pi = 3.14159265358979323846;
    const double two_pi = 6.28318530717958647692;
    const double hp = 1.57079632679489661923;
    double x = x_in;
    while (x > pi || x < (0.0 - pi)) {
        if (x > pi) {
            x = x - two_pi;
        } else {
            x = x + two_pi;
        }
    }
    double xf = x;
    if (x > hp) {
        xf = pi - x;
    } else if (x < (0.0 - hp)) {
        xf = (0.0 - pi) - x;
    }
    double sq = xf * xf;
    double p1 = 0.0000027557319223985893 + sq * (0.0 - 0.00000002505210838544172);
    double p3 = 0.008333333333333333 + sq * (0.0 - 0.0001984126984126984 + sq * p1);
    return xf * (1.0 + sq * (0.0 - 0.16666666666666666 + sq * p3));
}

static inline double poly_cos(double x) {
    return poly_sin(x + 1.57079632679489661923);
}

static inline Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static inline Vec3 vsub(Vec3 a, Vec3 b) {
    return v3(a.x - b.x, a.y - b.y, a.z - b.z);
}

static inline double vdot(Vec3 a, Vec3 b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

static inline Vec3 vcross(Vec3 a, Vec3 b) {
    return v3(
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    );
}

static inline Vec3 vnorm(Vec3 a) {
    double l = sqrt(vdot(a, a));
    if (l <= 1.0e-12) {
        return v3(0.0, 1.0, 0.0);
    }
    double inv = 1.0 / l;
    return v3(a.x * inv, a.y * inv, a.z * inv);
}

static double smooth_min(double a, double b, double k) {
    double h = clamp_d(0.5 + 0.5 * (b - a) / k, 0.0, 1.0);
    return b * (1.0 - h) + a * h - k * h * (1.0 - h);
}

static SceneBlobs init_scene_blobs(uint64_t seed) {
    SceneBlobs sb;
    uint64_t s = seed & U32_MASK;
    for (int i = 0; i < NUM_BLOBS; i++) {
        s = lcg_next(s);
        double ux = rand_u01(s);
        s = lcg_next(s);
        double uy = rand_u01(s);
        s = lcg_next(s);
        double uz = rand_u01(s);
        s = lcg_next(s);
        double ur = rand_u01(s);
        sb.cx[i] = -1.15 + 2.30 * ux;
        sb.cy[i] = -1.15 + 2.30 * uy;
        sb.cz[i] = -1.15 + 2.30 * uz;
        sb.rad[i] = 0.36 + 0.28 * ur;
    }
    return sb;
}

static double eval_sdf(const SceneBlobs *sb, double x, double y, double z, double phase) {
    /* Central torus */
    double rho = sqrt(x * x + z * z);
    double u = rho - 1.05;
    double d_torus = sqrt(u * u + y * y) - 0.38;

    /* Smooth-union of deterministic metaball spheres */
    double d = d_torus;
    for (int i = 0; i < NUM_BLOBS; i++) {
        double dx = x - sb->cx[i];
        double dy = y - sb->cy[i];
        double dz = z - sb->cz[i];
        double ds = sqrt(dx * dx + dy * dy + dz * dz) - sb->rad[i];
        d = smooth_min(d, ds, 0.28);
    }

    /* Triply-periodic Gyroid surface modulation */
    double gx = x * 2.1 + phase;
    double gy = y * 2.1 - phase * 0.5;
    double gz = z * 2.1 + phase * 0.25;
    double gyroid = poly_sin(gx) * poly_cos(gy)
        + poly_sin(gy) * poly_cos(gz)
        + poly_sin(gz) * poly_cos(gx);
    double d_mod = d + 0.11 * gyroid;

    /* Outer bounding sphere cap so surface stays cleanly enclosed */
    double r_len = sqrt(x * x + y * y + z * z);
    double d_bound = r_len - 2.05;
    return fmax2(d_mod, d_bound);
}

static void eval_slice(const SceneBlobs *sb, int gz, double phase, double *slice) {
    double z = DOMAIN_MIN + (double)gz * VOXEL_H;
    for (int gy = 0; gy < GRID_P; gy++) {
        double y = DOMAIN_MIN + (double)gy * VOXEL_H;
        int row = gy * GRID_P;
        for (int gx = 0; gx < GRID_P; gx++) {
            double x = DOMAIN_MIN + (double)gx * VOXEL_H;
            slice[row + gx] = eval_sdf(sb, x, y, z, phase);
        }
    }
}

static void mesh_ensure_verts(MeshBuf *mb) {
    if (mb->n_verts < mb->cap_verts) return;
    int64_t ncap = mb->cap_verts * 2;
    mb->vx = (double *)realloc(mb->vx, (size_t)ncap * sizeof(double));
    mb->vy = (double *)realloc(mb->vy, (size_t)ncap * sizeof(double));
    mb->vz = (double *)realloc(mb->vz, (size_t)ncap * sizeof(double));
    mb->snx = (double *)realloc(mb->snx, (size_t)ncap * sizeof(double));
    mb->sny = (double *)realloc(mb->sny, (size_t)ncap * sizeof(double));
    mb->snz = (double *)realloc(mb->snz, (size_t)ncap * sizeof(double));
    mb->cap_verts = ncap;
}

static void mesh_ensure_tris(MeshBuf *mb) {
    if (mb->n_tris < mb->cap_tris) return;
    int64_t ncap = mb->cap_tris * 2;
    mb->t0 = (int64_t *)realloc(mb->t0, (size_t)ncap * sizeof(int64_t));
    mb->t1 = (int64_t *)realloc(mb->t1, (size_t)ncap * sizeof(int64_t));
    mb->t2 = (int64_t *)realloc(mb->t2, (size_t)ncap * sizeof(int64_t));
    mb->fnx = (double *)realloc(mb->fnx, (size_t)ncap * sizeof(double));
    mb->fny = (double *)realloc(mb->fny, (size_t)ncap * sizeof(double));
    mb->fnz = (double *)realloc(mb->fnz, (size_t)ncap * sizeof(double));
    mb->cap_tris = ncap;
}

static inline uint64_t spatial_hash(int64_t qx, int64_t qy, int64_t qz) {
    uint64_t ux = (uint64_t)qx & U32_MASK;
    uint64_t uy = (uint64_t)qy & U32_MASK;
    uint64_t uz = (uint64_t)qz & U32_MASK;
    uint64_t h = (ux * 73856093ULL) & U32_MASK;
    h = (h ^ ((uy * 19349663ULL) & U32_MASK)) & U32_MASK;
    h = (h ^ ((uz * 83492791ULL) & U32_MASK)) & U32_MASK;
    h = (h ^ (h >> 16)) & U32_MASK;
    h = (h * 1103515245ULL) & U32_MASK;
    h = (h ^ (h >> 13)) & U32_MASK;
    return h & (uint64_t)HT_MASK;
}

static int64_t weld_vertex(MeshBuf *mb, Vec3 p) {
    int64_t qx = round_i64(p.x * QUANT_SCALE);
    int64_t qy = round_i64(p.y * QUANT_SCALE);
    int64_t qz = round_i64(p.z * QUANT_SCALE);
    uint64_t slot = spatial_hash(qx, qy, qz);
    mb->raw_verts += 1;

    for (int64_t step = 0; step < HT_CAP; step++) {
        mb->hash_probes += 1;
        int64_t vid = mb->ht_vid[slot];
        if (vid < 0) {
            int64_t new_id = mb->n_verts;
            mesh_ensure_verts(mb);
            mb->vx[new_id] = p.x;
            mb->vy[new_id] = p.y;
            mb->vz[new_id] = p.z;
            mb->snx[new_id] = 0.0;
            mb->sny[new_id] = 0.0;
            mb->snz[new_id] = 0.0;
            mb->n_verts = new_id + 1;

            mb->ht_qx[slot] = qx;
            mb->ht_qy[slot] = qy;
            mb->ht_qz[slot] = qz;
            mb->ht_vid[slot] = new_id;
            return new_id;
        }
        if (mb->ht_qx[slot] == qx && mb->ht_qy[slot] == qy && mb->ht_qz[slot] == qz) {
            mb->weld_hits += 1;
            return vid;
        }
        slot = (slot + 1ULL) & (uint64_t)HT_MASK;
    }
    return 0;
}

static Vec3 interp_edge(Vec3 pa, double fa, Vec3 pb, double fb, double iso) {
    double denom = fb - fa;
    double t = fabs_d(denom) <= 1.0e-12 ? 0.5 : clamp_d((iso - fa) / denom, 0.0, 1.0);
    return v3(
        pa.x + t * (pb.x - pa.x),
        pa.y + t * (pb.y - pa.y),
        pa.z + t * (pb.z - pa.z)
    );
}

static void emit_tri(MeshBuf *mb, Vec3 p0, Vec3 p1, Vec3 p2) {
    int64_t i0 = weld_vertex(mb, p0);
    int64_t i1 = weld_vertex(mb, p1);
    int64_t i2 = weld_vertex(mb, p2);
    if (i0 == i1 || i1 == i2 || i2 == i0) return;
    mesh_ensure_tris(mb);
    int64_t tid = mb->n_tris;
    mb->t0[tid] = i0;
    mb->t1[tid] = i1;
    mb->t2[tid] = i2;
    mb->fnx[tid] = 0.0;
    mb->fny[tid] = 0.0;
    mb->fnz[tid] = 0.0;
    mb->n_tris = tid + 1;
}

static void emit_quad(MeshBuf *mb, Vec3 p0, Vec3 p1, Vec3 p2, Vec3 p3) {
    emit_tri(mb, p0, p1, p2);
    emit_tri(mb, p0, p2, p3);
}

/*
 * Polygonize a single positively-oriented tetrahedron (v0, v1, v2, v3).
 * Winding convention: outward normal points from inside (f < iso) to outside (f >= iso).
 */
static void march_tet(
    MeshBuf *mb,
    Vec3 v0, double f0,
    Vec3 v1, double f1,
    Vec3 v2, double f2,
    Vec3 v3p, double f3,
    double iso
) {
    int mask = (f0 < iso ? 1 : 0)
        | (f1 < iso ? 2 : 0)
        | (f2 < iso ? 4 : 0)
        | (f3 < iso ? 8 : 0);
    if (mask == 0 || mask == 15) return;
    mb->active_tets += 1;

    switch (mask) {
        case 1:
            emit_tri(mb,
                interp_edge(v0, f0, v1, f1, iso),
                interp_edge(v0, f0, v2, f2, iso),
                interp_edge(v0, f0, v3p, f3, iso));
            break;
        case 14:
            emit_tri(mb,
                interp_edge(v0, f0, v1, f1, iso),
                interp_edge(v0, f0, v3p, f3, iso),
                interp_edge(v0, f0, v2, f2, iso));
            break;
        case 2:
            emit_tri(mb,
                interp_edge(v1, f1, v0, f0, iso),
                interp_edge(v1, f1, v3p, f3, iso),
                interp_edge(v1, f1, v2, f2, iso));
            break;
        case 13:
            emit_tri(mb,
                interp_edge(v1, f1, v0, f0, iso),
                interp_edge(v1, f1, v2, f2, iso),
                interp_edge(v1, f1, v3p, f3, iso));
            break;
        case 4:
            emit_tri(mb,
                interp_edge(v2, f2, v0, f0, iso),
                interp_edge(v2, f2, v1, f1, iso),
                interp_edge(v2, f2, v3p, f3, iso));
            break;
        case 11:
            emit_tri(mb,
                interp_edge(v2, f2, v0, f0, iso),
                interp_edge(v2, f2, v3p, f3, iso),
                interp_edge(v2, f2, v1, f1, iso));
            break;
        case 8:
            emit_tri(mb,
                interp_edge(v3p, f3, v0, f0, iso),
                interp_edge(v3p, f3, v2, f2, iso),
                interp_edge(v3p, f3, v1, f1, iso));
            break;
        case 7:
            emit_tri(mb,
                interp_edge(v3p, f3, v0, f0, iso),
                interp_edge(v3p, f3, v1, f1, iso),
                interp_edge(v3p, f3, v2, f2, iso));
            break;
        case 3:
            emit_quad(mb,
                interp_edge(v0, f0, v2, f2, iso),
                interp_edge(v0, f0, v3p, f3, iso),
                interp_edge(v1, f1, v3p, f3, iso),
                interp_edge(v1, f1, v2, f2, iso));
            break;
        case 12:
            emit_quad(mb,
                interp_edge(v0, f0, v2, f2, iso),
                interp_edge(v1, f1, v2, f2, iso),
                interp_edge(v1, f1, v3p, f3, iso),
                interp_edge(v0, f0, v3p, f3, iso));
            break;
        case 5:
            emit_quad(mb,
                interp_edge(v0, f0, v1, f1, iso),
                interp_edge(v2, f2, v1, f1, iso),
                interp_edge(v2, f2, v3p, f3, iso),
                interp_edge(v0, f0, v3p, f3, iso));
            break;
        case 10:
            emit_quad(mb,
                interp_edge(v0, f0, v1, f1, iso),
                interp_edge(v0, f0, v3p, f3, iso),
                interp_edge(v2, f2, v3p, f3, iso),
                interp_edge(v2, f2, v1, f1, iso));
            break;
        case 6:
            emit_quad(mb,
                interp_edge(v1, f1, v0, f0, iso),
                interp_edge(v1, f1, v3p, f3, iso),
                interp_edge(v2, f2, v3p, f3, iso),
                interp_edge(v2, f2, v0, f0, iso));
            break;
        case 9:
            emit_quad(mb,
                interp_edge(v1, f1, v0, f0, iso),
                interp_edge(v2, f2, v0, f0, iso),
                interp_edge(v2, f2, v3p, f3, iso),
                interp_edge(v1, f1, v3p, f3, iso));
            break;
        default:
            break;
    }
}

static void run_pass(const SceneBlobs *sb, double iso, double phase, TotalMetrics *tot) {
    MeshBuf mb;
    mb.ht_qx = (int64_t *)calloc(HT_CAP, sizeof(int64_t));
    mb.ht_qy = (int64_t *)calloc(HT_CAP, sizeof(int64_t));
    mb.ht_qz = (int64_t *)calloc(HT_CAP, sizeof(int64_t));
    mb.ht_vid = (int64_t *)malloc(HT_CAP * sizeof(int64_t));
    for (int i = 0; i < HT_CAP; i++) mb.ht_vid[i] = -1;

    mb.cap_verts = 16384;
    mb.n_verts = 0;
    mb.vx = (double *)malloc((size_t)mb.cap_verts * sizeof(double));
    mb.vy = (double *)malloc((size_t)mb.cap_verts * sizeof(double));
    mb.vz = (double *)malloc((size_t)mb.cap_verts * sizeof(double));
    mb.snx = (double *)malloc((size_t)mb.cap_verts * sizeof(double));
    mb.sny = (double *)malloc((size_t)mb.cap_verts * sizeof(double));
    mb.snz = (double *)malloc((size_t)mb.cap_verts * sizeof(double));

    mb.cap_tris = 32768;
    mb.n_tris = 0;
    mb.t0 = (int64_t *)malloc((size_t)mb.cap_tris * sizeof(int64_t));
    mb.t1 = (int64_t *)malloc((size_t)mb.cap_tris * sizeof(int64_t));
    mb.t2 = (int64_t *)malloc((size_t)mb.cap_tris * sizeof(int64_t));
    mb.fnx = (double *)malloc((size_t)mb.cap_tris * sizeof(double));
    mb.fny = (double *)malloc((size_t)mb.cap_tris * sizeof(double));
    mb.fnz = (double *)malloc((size_t)mb.cap_tris * sizeof(double));

    mb.active_tets = 0;
    mb.raw_verts = 0;
    mb.weld_hits = 0;
    mb.hash_probes = 0;

    double *s0 = (double *)malloc(SLICE_LEN * sizeof(double));
    double *s1 = (double *)malloc(SLICE_LEN * sizeof(double));
    eval_slice(sb, 0, phase, s0);

    for (int cz = 0; cz < GRID_N; cz++) {
        eval_slice(sb, cz + 1, phase, s1);
        double z0 = DOMAIN_MIN + (double)cz * VOXEL_H;
        for (int cy = 0; cy < GRID_N; cy++) {
            double y0 = DOMAIN_MIN + (double)cy * VOXEL_H;
            int r0 = cy * GRID_P;
            int r1 = (cy + 1) * GRID_P;
            for (int cx = 0; cx < GRID_N; cx++) {
                double cv[8];
                cv[0] = s0[r0 + cx];
                cv[1] = s0[r0 + cx + 1];
                cv[2] = s0[r1 + cx];
                cv[3] = s0[r1 + cx + 1];
                cv[4] = s1[r0 + cx];
                cv[5] = s1[r0 + cx + 1];
                cv[6] = s1[r1 + cx];
                cv[7] = s1[r1 + cx + 1];

                double mn = fmin2(fmin2(fmin2(cv[0], cv[1]), fmin2(cv[2], cv[3])),
                                  fmin2(fmin2(cv[4], cv[5]), fmin2(cv[6], cv[7])));
                double mx = fmax2(fmax2(fmax2(cv[0], cv[1]), fmax2(cv[2], cv[3])),
                                  fmax2(fmax2(cv[4], cv[5]), fmax2(cv[6], cv[7])));
                if (mx < iso || mn >= iso) continue;

                double x0 = DOMAIN_MIN + (double)cx * VOXEL_H;
                Vec3 cp[8];
                for (int c = 0; c < 8; c++) {
                    cp[c] = v3(
                        x0 + (double)CORNER_DX[c] * VOXEL_H,
                        y0 + (double)CORNER_DY[c] * VOXEL_H,
                        z0 + (double)CORNER_DZ[c] * VOXEL_H
                    );
                }

                for (int t = 0; t < 6; t++) {
                    int a = KUHN_TETS[t][0];
                    int b = KUHN_TETS[t][1];
                    int c = KUHN_TETS[t][2];
                    int d = KUHN_TETS[t][3];
                    march_tet(&mb, cp[a], cv[a], cp[b], cv[b], cp[c], cv[c], cp[d], cv[d], iso);
                }
            }
        }
        double *tmp = s0;
        s0 = s1;
        s1 = tmp;
    }

    /* Pass A: flat normals, area, signed volume, area-weighted smooth normal accumulation */
    double pass_area = 0.0;
    double pass_vol = 0.0;
    for (int64_t t = 0; t < mb.n_tris; t++) {
        int64_t i0 = mb.t0[t];
        int64_t i1 = mb.t1[t];
        int64_t i2 = mb.t2[t];
        Vec3 p0 = v3(mb.vx[i0], mb.vy[i0], mb.vz[i0]);
        Vec3 p1 = v3(mb.vx[i1], mb.vy[i1], mb.vz[i1]);
        Vec3 p2 = v3(mb.vx[i2], mb.vy[i2], mb.vz[i2]);

        Vec3 fn = vcross(vsub(p1, p0), vsub(p2, p0));
        double flen = sqrt(vdot(fn, fn));
        pass_area += 0.5 * flen;
        pass_vol += vdot(p0, vcross(p1, p2)) / 6.0;

        Vec3 nflat = flen <= 1.0e-12 ? v3(0.0, 1.0, 0.0) : v3(fn.x / flen, fn.y / flen, fn.z / flen);
        mb.fnx[t] = nflat.x;
        mb.fny[t] = nflat.y;
        mb.fnz[t] = nflat.z;

        mb.snx[i0] += fn.x;
        mb.sny[i0] += fn.y;
        mb.snz[i0] += fn.z;
        mb.snx[i1] += fn.x;
        mb.sny[i1] += fn.y;
        mb.snz[i1] += fn.z;
        mb.snx[i2] += fn.x;
        mb.sny[i2] += fn.y;
        mb.snz[i2] += fn.z;
    }

    /* Pass B: normalize welded smooth normals & fold vertices into FNV-1a digest */
    Hash64 h = tot->h;
    for (int64_t v = 0; v < mb.n_verts; v++) {
        Vec3 sn = vnorm(v3(mb.snx[v], mb.sny[v], mb.snz[v]));
        mb.snx[v] = sn.x;
        mb.sny[v] = sn.y;
        mb.snz[v] = sn.z;

        h = fnv64_i64(h, round_i64(mb.vx[v] * 1000.0));
        h = fnv64_i64(h, round_i64(mb.vy[v] * 1000.0));
        h = fnv64_i64(h, round_i64(mb.vz[v] * 1000.0));
        h = fnv64_i64(h, round_i64(sn.x * 1000.0));
        h = fnv64_i64(h, round_i64(sn.y * 1000.0));
        h = fnv64_i64(h, round_i64(sn.z * 1000.0));
    }

    /* Pass C: flat-vs-smooth normal coherence & topology digest */
    double pass_align = 0.0;
    for (int64_t t = 0; t < mb.n_tris; t++) {
        int64_t i0 = mb.t0[t];
        int64_t i1 = mb.t1[t];
        int64_t i2 = mb.t2[t];
        Vec3 avg_sn = vnorm(v3(
            mb.snx[i0] + mb.snx[i1] + mb.snx[i2],
            mb.sny[i0] + mb.sny[i1] + mb.sny[i2],
            mb.snz[i0] + mb.snz[i1] + mb.snz[i2]
        ));
        Vec3 nf = v3(mb.fnx[t], mb.fny[t], mb.fnz[t]);
        double al = vdot(nf, avg_sn);
        pass_align += al;

        h = fnv64_i64(h, i0);
        h = fnv64_i64(h, i1);
        h = fnv64_i64(h, i2);
        h = fnv64_i64(h, round_i64(al * 10000.0));
    }

    tot->active_tets += mb.active_tets;
    tot->raw_verts += mb.raw_verts;
    tot->welded_verts += mb.n_verts;
    tot->tris += mb.n_tris;
    tot->weld_hits += mb.weld_hits;
    tot->hash_probes += mb.hash_probes;
    tot->area += pass_area;
    tot->vol += pass_vol;
    tot->align += pass_align;
    tot->h = h;

    free(s0);
    free(s1);
    free(mb.ht_qx);
    free(mb.ht_qy);
    free(mb.ht_qz);
    free(mb.ht_vid);
    free(mb.vx);
    free(mb.vy);
    free(mb.vz);
    free(mb.snx);
    free(mb.sny);
    free(mb.snz);
    free(mb.t0);
    free(mb.t1);
    free(mb.t2);
    free(mb.fnx);
    free(mb.fny);
    free(mb.fnz);
}

static int parse_scale(const char *s) {
    int acc = 0;
    if (!s || !s[0]) return 1;
    for (int i = 0; s[i]; i++) {
        int d = (int)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int passes = BASE_PASSES * scale;
    SceneBlobs sb = init_scene_blobs(0x5A17C3D1ULL);

    TotalMetrics tot;
    memset(&tot, 0, sizeof(tot));
    tot.h.hi = FNV_INIT_HI;
    tot.h.lo = FNV_INIT_LO;

    for (int p = 0; p < passes; p++) {
        double iso = -0.12 + 0.06 * (double)p;
        double phase = 0.22 * (double)p;
        run_pass(&sb, iso, phase, &tot);
    }

    int64_t area_e4 = round_i64(tot.area * 1.0e4);
    int64_t vol_e4 = round_i64(tot.vol * 1.0e4);
    int64_t align_e6 = tot.tris > 0 ? round_i64((tot.align / (double)tot.tris) * 1.0e6) : 0;

    printf(
        "render_marching_tetrahedra_iso scale=%d grid=%dx%dx%d passes=%d\n",
        scale, GRID_N, GRID_N, GRID_N, passes
    );
    printf(
        "result active_tets=%lld raw_verts=%lld welded_verts=%lld tris=%lld "
        "weld_hits=%lld hash_probes=%lld area_e4=%lld vol_e4=%lld align_e6=%lld "
        "fnv64=%08x%08x\n",
        (long long)tot.active_tets,
        (long long)tot.raw_verts,
        (long long)tot.welded_verts,
        (long long)tot.tris,
        (long long)tot.weld_hits,
        (long long)tot.hash_probes,
        (long long)area_e4,
        (long long)vol_e4,
        (long long)align_e6,
        (unsigned int)tot.h.hi,
        (unsigned int)tot.h.lo
    );
    return 0;
}
