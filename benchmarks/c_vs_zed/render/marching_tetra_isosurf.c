/*
 * 3D Marching Tetrahedra Isosurface Mesh Extraction on a 28x28x28 Gyroid Scalar Field.
 *
 * Evaluates a bounded Schoen gyroid scalar field across 120 (isovalue, phase) sweeps on a
 * 28x28x28 voxel grid (29x29x29 = 24,389 samples, 21,952 cells, 131,712 Kuhn tetrahedra
 * per pass), extracts watertight oriented triangle meshes via the exact 16-case Marching
 * Tetrahedra table, and accumulates exact triangle count, surface area, signed volume,
 * and a 64-bit FNV-1a vertex checksum.
 *
 * Pure C99, zero external dependencies beyond libc + -lm.
 * Strict IEEE-754 double + hardware sqrt with deterministic polynomial sin/cos for
 * 100% bit-exact parity with benchmarks/c_vs_zed/render/marching_tetra_isosurf.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_N 28
#define GRID_P 29
#define SLICE_LEN (GRID_P * GRID_P)
#define FIELD_LEN (GRID_P * GRID_P * GRID_P)
#define N_PASSES 120
#define DOMAIN_MIN (-3.5)
#define VOXEL_H 0.25
#define GYROID_K 1.75
#define FNV_INIT_HI 3421674724ULL
#define FNV_INIT_LO 2216829733ULL
#define M32_MASK 0xFFFFFFFFULL

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

typedef struct {
    int64_t active_tets;
    int64_t tris;
    double area;
    double vol;
    uint64_t fnv_hi;
    uint64_t fnv_lo;
} AccState;

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static double clamp01(double x) {
    if (x < 0.0) return 0.0;
    if (x > 1.0) return 1.0;
    return x;
}

static double poly_sin(double x_in) {
    const double pi = 3.14159265358979323846;
    const double hp = 1.57079632679489661923;
    const double tau = 6.28318530717958647692;
    double x = x_in;
    while (x > pi || x < 0.0 - pi) {
        if (x > pi) {
            x = x - tau;
        } else {
            x = x + tau;
        }
    }
    double xf = x;
    if (x > hp) {
        xf = pi - x;
    } else if (x < 0.0 - hp) {
        xf = 0.0 - pi - x;
    }
    double sq = xf * xf;
    double p1 = 0.0000027557319223985893 + sq * (0.0 - 0.00000002505210838544172);
    double p3 = 0.008333333333333333 + sq * (0.0 - 0.0001984126984126984 + sq * p1);
    return xf * (1.0 + sq * (0.0 - 0.16666666666666666 + sq * p3));
}

static double poly_cos(double x) {
    return poly_sin(x + 1.57079632679489661923);
}

static void fnv_byte(uint64_t *hi, uint64_t *lo, int64_t b) {
    uint64_t xlo = (*lo ^ ((uint64_t)b & 255ULL)) & M32_MASK;
    uint64_t xhi = *hi & M32_MASK;
    /* Multiply 64-bit (xhi:xlo) by FNV prime 0x00000100_000001B3 (435 + 2^40). */
    uint64_t prod_lo = xlo * 435ULL;
    uint64_t carry = prod_lo >> 32;
    uint64_t new_lo = prod_lo & M32_MASK;
    uint64_t new_hi = (xhi * 435ULL + ((xlo & 0xFFFFFFULL) << 8) + carry) & M32_MASK;
    *hi = new_hi;
    *lo = new_lo;
}

static void fnv_q24(uint64_t *hi, uint64_t *lo, int64_t q) {
    int64_t u = q + 1000000;
    if (u < 0) u = 0;
    fnv_byte(hi, lo, u & 255);
    fnv_byte(hi, lo, (u >> 8) & 255);
    fnv_byte(hi, lo, (u >> 16) & 255);
}

static int64_t quantize_e4(double x) {
    double adj = x >= 0.0 ? (x * 1.0e4 + 0.5) : (x * 1.0e4 - 0.5);
    return (int64_t)adj;
}

static Vec3 interp_edge(Vec3 pa, Vec3 pb, double va, double vb, double iso) {
    double denom = vb - va;
    double t = fabs_d(denom) <= 1.0e-15 ? 0.5 : clamp01((iso - va) / denom);
    Vec3 out;
    out.x = pa.x + t * (pb.x - pa.x);
    out.y = pa.y + t * (pb.y - pa.y);
    out.z = pa.z + t * (pb.z - pa.z);
    return out;
}

static void emit_tri(AccState *acc, Vec3 a, Vec3 b, Vec3 c) {
    double e1x = b.x - a.x;
    double e1y = b.y - a.y;
    double e1z = b.z - a.z;
    double e2x = c.x - a.x;
    double e2y = c.y - a.y;
    double e2z = c.z - a.z;
    double cx = e1y * e2z - e1z * e2y;
    double cy = e1z * e2x - e1x * e2z;
    double cz = e1x * e2y - e1y * e2x;
    double area = 0.5 * sqrt(cx * cx + cy * cy + cz * cz);

    double bcx = b.y * c.z - b.z * c.y;
    double bcy = b.z * c.x - b.x * c.z;
    double bcz = b.x * c.y - b.y * c.x;
    double vol = (a.x * bcx + a.y * bcy + a.z * bcz) / 6.0;

    acc->tris += 1;
    acc->area += area;
    acc->vol += vol;

    fnv_q24(&acc->fnv_hi, &acc->fnv_lo, quantize_e4(a.x));
    fnv_q24(&acc->fnv_hi, &acc->fnv_lo, quantize_e4(a.y));
    fnv_q24(&acc->fnv_hi, &acc->fnv_lo, quantize_e4(a.z));
    fnv_q24(&acc->fnv_hi, &acc->fnv_lo, quantize_e4(b.x));
    fnv_q24(&acc->fnv_hi, &acc->fnv_lo, quantize_e4(b.y));
    fnv_q24(&acc->fnv_hi, &acc->fnv_lo, quantize_e4(b.z));
    fnv_q24(&acc->fnv_hi, &acc->fnv_lo, quantize_e4(c.x));
    fnv_q24(&acc->fnv_hi, &acc->fnv_lo, quantize_e4(c.y));
    fnv_q24(&acc->fnv_hi, &acc->fnv_lo, quantize_e4(c.z));
}

static void march_tetra(
    AccState *acc,
    Vec3 p0, Vec3 p1, Vec3 p2, Vec3 p3,
    double v0, double v1, double v2, double v3,
    double iso
) {
    int mask = (v0 < iso ? 1 : 0)
        | (v1 < iso ? 2 : 0)
        | (v2 < iso ? 4 : 0)
        | (v3 < iso ? 8 : 0);
    if (mask == 0 || mask == 15) {
        return;
    }
    acc->active_tets += 1;
    if (mask == 1 || mask == 14) {
        Vec3 e01 = interp_edge(p0, p1, v0, v1, iso);
        Vec3 e02 = interp_edge(p0, p2, v0, v2, iso);
        Vec3 e03 = interp_edge(p0, p3, v0, v3, iso);
        if (mask == 1) {
            emit_tri(acc, e01, e02, e03);
        } else {
            emit_tri(acc, e01, e03, e02);
        }
    } else if (mask == 2 || mask == 13) {
        Vec3 e01 = interp_edge(p0, p1, v0, v1, iso);
        Vec3 e12 = interp_edge(p1, p2, v1, v2, iso);
        Vec3 e13 = interp_edge(p1, p3, v1, v3, iso);
        if (mask == 2) {
            emit_tri(acc, e01, e13, e12);
        } else {
            emit_tri(acc, e01, e12, e13);
        }
    } else if (mask == 4 || mask == 11) {
        Vec3 e02 = interp_edge(p0, p2, v0, v2, iso);
        Vec3 e12 = interp_edge(p1, p2, v1, v2, iso);
        Vec3 e23 = interp_edge(p2, p3, v2, v3, iso);
        if (mask == 4) {
            emit_tri(acc, e02, e12, e23);
        } else {
            emit_tri(acc, e02, e23, e12);
        }
    } else if (mask == 8 || mask == 7) {
        Vec3 e03 = interp_edge(p0, p3, v0, v3, iso);
        Vec3 e13 = interp_edge(p1, p3, v1, v3, iso);
        Vec3 e23 = interp_edge(p2, p3, v2, v3, iso);
        if (mask == 8) {
            emit_tri(acc, e03, e23, e13);
        } else {
            emit_tri(acc, e03, e13, e23);
        }
    } else if (mask == 3 || mask == 12) {
        Vec3 e02 = interp_edge(p0, p2, v0, v2, iso);
        Vec3 e03 = interp_edge(p0, p3, v0, v3, iso);
        Vec3 e12 = interp_edge(p1, p2, v1, v2, iso);
        Vec3 e13 = interp_edge(p1, p3, v1, v3, iso);
        if (mask == 3) {
            emit_tri(acc, e02, e03, e13);
            emit_tri(acc, e02, e13, e12);
        } else {
            emit_tri(acc, e02, e13, e03);
            emit_tri(acc, e02, e12, e13);
        }
    } else if (mask == 5 || mask == 10) {
        Vec3 e01 = interp_edge(p0, p1, v0, v1, iso);
        Vec3 e03 = interp_edge(p0, p3, v0, v3, iso);
        Vec3 e12 = interp_edge(p1, p2, v1, v2, iso);
        Vec3 e23 = interp_edge(p2, p3, v2, v3, iso);
        if (mask == 5) {
            emit_tri(acc, e01, e12, e23);
            emit_tri(acc, e01, e23, e03);
        } else {
            emit_tri(acc, e01, e23, e12);
            emit_tri(acc, e01, e03, e23);
        }
    } else {
        /* mask == 6 || mask == 9 */
        Vec3 e01 = interp_edge(p0, p1, v0, v1, iso);
        Vec3 e02 = interp_edge(p0, p2, v0, v2, iso);
        Vec3 e13 = interp_edge(p1, p3, v1, v3, iso);
        Vec3 e23 = interp_edge(p2, p3, v2, v3, iso);
        if (mask == 6) {
            emit_tri(acc, e01, e13, e23);
            emit_tri(acc, e01, e23, e02);
        } else {
            emit_tri(acc, e01, e23, e13);
            emit_tri(acc, e01, e02, e23);
        }
    }
}

static void build_gyroid_field(double *field, double phase) {
    double sx[GRID_P], cx[GRID_P];
    double sy[GRID_P], cy[GRID_P];
    double sz[GRID_P], cz[GRID_P];
    double coord[GRID_P];
    for (int i = 0; i < GRID_P; ++i) {
        double c = DOMAIN_MIN + (double)i * VOXEL_H;
        coord[i] = c;
        double wx = GYROID_K * c + phase;
        double wy = GYROID_K * c - 0.5 * phase;
        double wz = GYROID_K * c + 0.25 * phase;
        sx[i] = poly_sin(wx);
        cx[i] = poly_cos(wx);
        sy[i] = poly_sin(wy);
        cy[i] = poly_cos(wy);
        sz[i] = poly_sin(wz);
        cz[i] = poly_cos(wz);
    }
    for (int iz = 0; iz < GRID_P; ++iz) {
        double z = coord[iz];
        double z2 = z * z;
        double szv = sz[iz];
        double czv = cz[iz];
        int z_off = iz * SLICE_LEN;
        for (int iy = 0; iy < GRID_P; ++iy) {
            double y = coord[iy];
            double yz2 = y * y + z2;
            double syv = sy[iy];
            double cyv = cy[iy];
            double t_yz = syv * czv;
            int row_off = z_off + iy * GRID_P;
            for (int ix = 0; ix < GRID_P; ++ix) {
                double x = coord[ix];
                double r2 = x * x + yz2;
                double gyr = sx[ix] * cyv + t_yz + szv * cx[ix];
                double env = 0.45 * (r2 - 7.84);
                field[row_off + ix] = gyr + env;
            }
        }
    }
}

static void march_pass(AccState *acc, const double *field, double iso) {
    for (int iz = 0; iz < GRID_N; ++iz) {
        double z0 = DOMAIN_MIN + (double)iz * VOXEL_H;
        double z1 = z0 + VOXEL_H;
        int z0_off = iz * SLICE_LEN;
        int z1_off = (iz + 1) * SLICE_LEN;
        for (int iy = 0; iy < GRID_N; ++iy) {
            double y0 = DOMAIN_MIN + (double)iy * VOXEL_H;
            double y1 = y0 + VOXEL_H;
            int r00 = z0_off + iy * GRID_P;
            int r10 = z0_off + (iy + 1) * GRID_P;
            int r01 = z1_off + iy * GRID_P;
            int r11 = z1_off + (iy + 1) * GRID_P;
            for (int ix = 0; ix < GRID_N; ++ix) {
                double v0 = field[r00 + ix];
                double v1 = field[r00 + ix + 1];
                double v2 = field[r10 + ix + 1];
                double v3 = field[r10 + ix];
                double v4 = field[r01 + ix];
                double v5 = field[r01 + ix + 1];
                double v6 = field[r11 + ix + 1];
                double v7 = field[r11 + ix];
                int inside = (v0 < iso) + (v1 < iso) + (v2 < iso) + (v3 < iso)
                    + (v4 < iso) + (v5 < iso) + (v6 < iso) + (v7 < iso);
                if (inside == 0 || inside == 8) {
                    continue;
                }
                double x0 = DOMAIN_MIN + (double)ix * VOXEL_H;
                double x1 = x0 + VOXEL_H;
                Vec3 c0 = {x0, y0, z0};
                Vec3 c1 = {x1, y0, z0};
                Vec3 c2 = {x1, y1, z0};
                Vec3 c3 = {x0, y1, z0};
                Vec3 c4 = {x0, y0, z1};
                Vec3 c5 = {x1, y0, z1};
                Vec3 c6 = {x1, y1, z1};
                Vec3 c7 = {x0, y1, z1};
                /* Kuhn 6-tetrahedra decomposition sharing main diagonal (c0, c6). */
                march_tetra(acc, c0, c5, c1, c6, v0, v5, v1, v6, iso);
                march_tetra(acc, c0, c1, c2, c6, v0, v1, v2, v6, iso);
                march_tetra(acc, c0, c2, c3, c6, v0, v2, v3, v6, iso);
                march_tetra(acc, c0, c3, c7, c6, v0, v3, v7, v6, iso);
                march_tetra(acc, c0, c7, c4, c6, v0, v7, v4, v6, iso);
                march_tetra(acc, c0, c4, c5, c6, v0, v4, v5, v6, iso);
            }
        }
    }
}

int main(void) {
    double *field = (double *)malloc((size_t)FIELD_LEN * sizeof(double));
    if (field == NULL) {
        return 1;
    }
    AccState acc;
    acc.active_tets = 0;
    acc.tris = 0;
    acc.area = 0.0;
    acc.vol = 0.0;
    acc.fnv_hi = FNV_INIT_HI;
    acc.fnv_lo = FNV_INIT_LO;

    for (int p = 0; p < N_PASSES; ++p) {
        double iso = -0.36 + 0.006 * (double)p;
        double phase = 0.05 * (double)p;
        build_gyroid_field(field, phase);
        march_pass(&acc, field, iso);
    }

    free(field);
    int64_t area_e4 = quantize_e4(acc.area);
    int64_t vol_e4 = quantize_e4(acc.vol);
    printf(
        "marching_tetra_isosurf grid=%dx%dx%d passes=%d active_tets=%lld "
        "tris=%lld area_e4=%lld vol_e4=%lld vhash=%08x%08x\n",
        GRID_N, GRID_N, GRID_N, N_PASSES,
        (long long)acc.active_tets,
        (long long)acc.tris,
        (long long)area_e4,
        (long long)vol_e4,
        (unsigned)acc.fnv_hi,
        (unsigned)acc.fnv_lo
    );
    return 0;
}
