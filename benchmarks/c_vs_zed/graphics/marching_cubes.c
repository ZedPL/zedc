/* 3D Marching Cubes Isosurface Extraction over a Gyroid + Metaball 3D Scalar Field.
 *
 * - Evaluates combined Gyroid TPMS + 3-Metaball scalar field on an (N+1)^3 grid over [-3, 3]^3
 * - Builds exact 256-entry watertight Marching Cubes triangle lookup table (packed 60-bit entries)
 * - Classifies each cube's 8-bit iso-configuration via O(1) lookup table
 * - Interpolates edge vertices, computes triangle count, total surface area, and
 *   bit-exact IEEE-754 64-bit FNV-1a checksum of triangle centroids and unit normals
 *
 * Scales: 1x -> 24^3 cubes (CLI arg 1 or 24), 8x -> 48^3 cubes (CLI arg 8 or 48).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const double PI = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double ISO_LEVEL = 0.25;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double x;
    double y;
    double z;
} Vec3;

static double fabs_mc(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static double sin_mc(double x) {
    double r = x;
    while (r > PI) r = r - TWO_PI;
    while (r < (0.0 - PI)) r = r + TWO_PI;
    if (r > HALF_PI) {
        r = PI - r;
    } else if (r < (0.0 - HALF_PI)) {
        r = (0.0 - PI) - r;
    }
    double x2 = r * r;
    double p = 1.0 - x2 / 156.0;
    p = 1.0 - (x2 / 110.0) * p;
    p = 1.0 - (x2 / 72.0) * p;
    p = 1.0 - (x2 / 42.0) * p;
    p = 1.0 - (x2 / 20.0) * p;
    p = 1.0 - (x2 / 6.0) * p;
    return r * p;
}

static double cos_mc(double x) {
    return sin_mc(x + HALF_PI);
}

static double sqrt_mc(double s) {
    if (s <= 0.0) return 0.0;
    double g = (s >= 1.0) ? s : 1.0;
    for (int i = 0; i < 32; i++) {
        g = 0.5 * (g + s / g);
    }
    return g;
}

static int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    double z = (x == 0.0) ? 0.0 : x;
    uint64_t u = 0;
    memcpy(&u, &z, sizeof(u));
    for (int b = 0; b < 8; b++) {
        h ^= (u >> (b * 8)) & 0xFFULL;
        h *= FNV64_PRIME;
    }
    return h;
}

static double eval_field(double x, double y, double z) {
    double kx = 1.6 * x;
    double ky = 1.6 * y;
    double kz = 1.6 * z;
    double g = sin_mc(kx) * cos_mc(ky) + sin_mc(ky) * cos_mc(kz) + sin_mc(kz) * cos_mc(kx);
    double dx0 = x + 0.9, dy0 = y + 0.7, dz0 = z + 0.5;
    double m0 = 0.95 / (dx0 * dx0 + dy0 * dy0 + dz0 * dz0 + 0.25);
    double dx1 = x - 1.1, dy1 = y - 0.8, dz1 = z + 0.4;
    double m1 = 0.85 / (dx1 * dx1 + dy1 * dy1 + dz1 * dz1 + 0.25);
    double dx2 = x + 0.2, dy2 = y - 0.5, dz2 = z - 1.0;
    double m2 = 0.90 / (dx2 * dx2 + dy2 * dy2 + dz2 * dz2 + 0.25);
    return 0.45 * g + (m0 + m1 + m2) - 0.12 * (x * x + y * y + z * z);
}

static int edge_id(int a, int b) {
    int lo = (a < b) ? a : b;
    int hi = (a < b) ? b : a;
    if (lo == 0 && hi == 1) return 0;
    if (lo == 1 && hi == 2) return 1;
    if (lo == 2 && hi == 3) return 2;
    if (lo == 0 && hi == 3) return 3;
    if (lo == 4 && hi == 5) return 4;
    if (lo == 5 && hi == 6) return 5;
    if (lo == 6 && hi == 7) return 6;
    if (lo == 4 && hi == 7) return 7;
    if (lo == 0 && hi == 4) return 8;
    if (lo == 1 && hi == 5) return 9;
    if (lo == 2 && hi == 6) return 10;
    return 11;
}

static void build_tri_table(int64_t tri_table[256]) {
    static const int faces[24] = {
        0, 3, 2, 1,
        4, 5, 6, 7,
        0, 1, 5, 4,
        3, 7, 6, 2,
        0, 4, 7, 3,
        1, 2, 6, 5
    };
    for (int ci = 0; ci < 256; ci++) {
        int next_e[12];
        for (int e = 0; e < 12; e++) next_e[e] = -1;
        for (int f = 0; f < 6; f++) {
            int fv[4];
            int fb[4];
            for (int k = 0; k < 4; k++) {
                fv[k] = faces[f * 4 + k];
                fb[k] = (ci >> fv[k]) & 1;
            }
            for (int k = 0; k < 4; k++) {
                int prev = (k + 3) & 3;
                if (fb[k] == 1 && fb[prev] == 0) {
                    int e_in = edge_id(fv[prev], fv[k]);
                    int j = k;
                    while (fb[(j + 1) & 3] == 1) {
                        j = (j + 1) & 3;
                    }
                    int e_out = edge_id(fv[j], fv[(j + 1) & 3]);
                    next_e[e_in] = e_out;
                }
            }
        }
        int vis[12] = {0};
        int64_t packed = 0;
        int n_idx = 0;
        for (int e = 0; e < 12; e++) {
            if (next_e[e] < 0 || vis[e]) continue;
            int cyc[12];
            int clen = 0;
            int cur = e;
            while (!vis[cur]) {
                vis[cur] = 1;
                cyc[clen++] = cur;
                cur = next_e[cur];
            }
            for (int i = 1; i + 1 < clen; i++) {
                packed |= ((int64_t)cyc[0]) << (n_idx * 4);
                packed |= ((int64_t)cyc[i]) << ((n_idx + 1) * 4);
                packed |= ((int64_t)cyc[i + 1]) << ((n_idx + 2) * 4);
                n_idx += 3;
            }
        }
        int n_tris = n_idx / 3;
        tri_table[ci] = packed | (((int64_t)n_tris) << 60);
    }
}

static Vec3 lerp_pt(
    double x1, double y1, double z1, double v1,
    double x2, double y2, double z2, double v2
) {
    double denom = v2 - v1;
    double t = (fabs_mc(denom) < 1.0e-12) ? 0.5 : ((ISO_LEVEL - v1) / denom);
    Vec3 p;
    p.x = x1 + t * (x2 - x1);
    p.y = y1 + t * (y2 - y1);
    p.z = z1 + t * (z2 - z1);
    return p;
}

static Vec3 edge_vertex(
    int e, double x0, double y0, double z0, double h,
    double v0, double v1, double v2, double v3,
    double v4, double v5, double v6, double v7
) {
    double x1 = x0 + h, y1 = y0 + h, z1 = z0 + h;
    switch (e) {
        case 0:  return lerp_pt(x0, y0, z0, v0, x1, y0, z0, v1);
        case 1:  return lerp_pt(x1, y0, z0, v1, x1, y1, z0, v2);
        case 2:  return lerp_pt(x1, y1, z0, v2, x0, y1, z0, v3);
        case 3:  return lerp_pt(x0, y1, z0, v3, x0, y0, z0, v0);
        case 4:  return lerp_pt(x0, y0, z1, v4, x1, y0, z1, v5);
        case 5:  return lerp_pt(x1, y0, z1, v5, x1, y1, z1, v6);
        case 6:  return lerp_pt(x1, y1, z1, v6, x0, y1, z1, v7);
        case 7:  return lerp_pt(x0, y1, z1, v7, x0, y0, z1, v4);
        case 8:  return lerp_pt(x0, y0, z0, v0, x0, y0, z1, v4);
        case 9:  return lerp_pt(x1, y0, z0, v1, x1, y0, z1, v5);
        case 10: return lerp_pt(x1, y1, z0, v2, x1, y1, z1, v6);
        default: return lerp_pt(x0, y1, z0, v3, x0, y1, z1, v7);
    }
}

static int parse_grid_n(const char *s) {
    if (!s || !s[0]) return 24;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return 24;
        acc = acc * 10 + (s[i] - '0');
    }
    if (acc == 1) return 24;
    if (acc == 8) return 48;
    return (acc >= 4 && acc <= 128) ? (int)acc : 24;
}

int main(int argc, char **argv) {
    int n = (argc > 1) ? parse_grid_n(argv[1]) : 24;
    int n1 = n + 1;
    int total_pts = n1 * n1 * n1;
    double h = 6.0 / (double)n;

    int64_t tri_table[256];
    build_tri_table(tri_table);

    double *grid = (double *)malloc((size_t)total_pts * sizeof(double));
    if (!grid) return 1;

    for (int iz = 0; iz < n1; iz++) {
        double z = -3.0 + (double)iz * h;
        for (int iy = 0; iy < n1; iy++) {
            double y = -3.0 + (double)iy * h;
            int base = (iz * n1 + iy) * n1;
            for (int ix = 0; ix < n1; ix++) {
                double x = -3.0 + (double)ix * h;
                grid[base + ix] = eval_field(x, y, z);
            }
        }
    }

    int64_t active = 0;
    int64_t tris = 0;
    double total_area = 0.0;
    uint64_t hash = FNV64_OFFSET;
    int plane = n1 * n1;

    for (int iz = 0; iz < n; iz++) {
        double z0 = -3.0 + (double)iz * h;
        for (int iy = 0; iy < n; iy++) {
            double y0 = -3.0 + (double)iy * h;
            int row0 = (iz * n1 + iy) * n1;
            for (int ix = 0; ix < n; ix++) {
                int b0 = row0 + ix;
                int b1 = b0 + n1;
                int b4 = b0 + plane;
                int b5 = b4 + n1;
                double v0 = grid[b0], v1 = grid[b0 + 1];
                double v2 = grid[b1 + 1], v3 = grid[b1];
                double v4 = grid[b4], v5 = grid[b4 + 1];
                double v6 = grid[b5 + 1], v7 = grid[b5];

                int ci = 0;
                if (v0 < ISO_LEVEL) ci |= 1;
                if (v1 < ISO_LEVEL) ci |= 2;
                if (v2 < ISO_LEVEL) ci |= 4;
                if (v3 < ISO_LEVEL) ci |= 8;
                if (v4 < ISO_LEVEL) ci |= 16;
                if (v5 < ISO_LEVEL) ci |= 32;
                if (v6 < ISO_LEVEL) ci |= 64;
                if (v7 < ISO_LEVEL) ci |= 128;
                if (ci == 0 || ci == 255) continue;

                active += 1;
                double x0 = -3.0 + (double)ix * h;
                int64_t packed = tri_table[ci];
                int nt = (int)(packed >> 60);
                for (int t = 0; t < nt; t++) {
                    int sh = t * 12;
                    int e0 = (int)((packed >> sh) & 15);
                    int e1 = (int)((packed >> (sh + 4)) & 15);
                    int e2 = (int)((packed >> (sh + 8)) & 15);
                    Vec3 p0 = edge_vertex(e0, x0, y0, z0, h, v0, v1, v2, v3, v4, v5, v6, v7);
                    Vec3 p1 = edge_vertex(e1, x0, y0, z0, h, v0, v1, v2, v3, v4, v5, v6, v7);
                    Vec3 p2 = edge_vertex(e2, x0, y0, z0, h, v0, v1, v2, v3, v4, v5, v6, v7);
                    double ux = p1.x - p0.x, uy = p1.y - p0.y, uz = p1.z - p0.z;
                    double wx = p2.x - p0.x, wy = p2.y - p0.y, wz = p2.z - p0.z;
                    double crx = uy * wz - uz * wy;
                    double cry = uz * wx - ux * wz;
                    double crz = ux * wy - uy * wx;
                    double len = sqrt_mc(crx * crx + cry * cry + crz * crz);
                    total_area = total_area + 0.5 * len;
                    tris += 1;

                    double cx = (p0.x + p1.x + p2.x) / 3.0;
                    double cy = (p0.y + p1.y + p2.y) / 3.0;
                    double cz = (p0.z + p1.z + p2.z) / 3.0;
                    double nx = (len > 1.0e-12) ? (crx / len) : 0.0;
                    double ny = (len > 1.0e-12) ? (cry / len) : 0.0;
                    double nz = (len > 1.0e-12) ? (crz / len) : 0.0;

                    hash = fnv64_f64(hash, cx);
                    hash = fnv64_f64(hash, cy);
                    hash = fnv64_f64(hash, cz);
                    hash = fnv64_f64(hash, nx);
                    hash = fnv64_f64(hash, ny);
                    hash = fnv64_f64(hash, nz);
                }
            }
        }
    }

    int64_t area_e6 = round_i64(total_area * 1.0e6);
    printf("bench=marching_cubes grid=%dx%dx%d cubes=%d active=%lld tris=%lld\n",
           n, n, n, n * n * n, (long long)active, (long long)tris);
    printf("result area_e6=%lld fnv64=%016llx\n",
           (long long)area_e6, (unsigned long long)hash);

    free(grid);
    return 0;
}
