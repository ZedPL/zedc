/*
 * 3D Delaunay Tetrahedralization & Quality Flip Benchmark (C99 Reference).
 *
 * Performs incremental 3D Bowyer-Watson tetrahedralization with exact 64-bit
 * integer orient3d and insphere determinant predicates, followed by 2-3
 * bistellar sliver-removal quality flips and topological Euler characteristic
 * (chi = V - E + F - T) + exact 6x mesh volume verification over N * 4
 * deterministic 125-point 3D clouds (1x: N=1, 8x: N=8).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int GRID_X = 5;
static const int GRID_Y = 5;
static const int GRID_Z = 5;
static const int NPTS = 125;
static const int TCAP = 4096;
static const int FCAP = 4096;
static const int HT_EDGE_SZ = 4096;
static const int HT_FACE_SZ = 8192;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

static inline int64_t orient3d(const int64_t *pts, int a, int b, int c, int d) {
    int64_t dx = pts[d * 3], dy = pts[d * 3 + 1], dz = pts[d * 3 + 2];
    int64_t adx = pts[a * 3] - dx, ady = pts[a * 3 + 1] - dy, adz = pts[a * 3 + 2] - dz;
    int64_t bdx = pts[b * 3] - dx, bdy = pts[b * 3 + 1] - dy, bdz = pts[b * 3 + 2] - dz;
    int64_t cdx = pts[c * 3] - dx, cdy = pts[c * 3 + 1] - dy, cdz = pts[c * 3 + 2] - dz;
    return adx * (bdy * cdz - bdz * cdy)
         - ady * (bdx * cdz - bdz * cdx)
         + adz * (bdx * cdy - bdy * cdx);
}

static inline int64_t insphere(const int64_t *pts, int a, int b, int c, int d, int p) {
    int64_t qx = pts[p * 3], qy = pts[p * 3 + 1], qz = pts[p * 3 + 2];
    int64_t ax = pts[a * 3] - qx, ay = pts[a * 3 + 1] - qy, az = pts[a * 3 + 2] - qz;
    int64_t bx = pts[b * 3] - qx, by = pts[b * 3 + 1] - qy, bz = pts[b * 3 + 2] - qz;
    int64_t cx = pts[c * 3] - qx, cy = pts[c * 3 + 1] - qy, cz = pts[c * 3 + 2] - qz;
    int64_t dx = pts[d * 3] - qx, dy = pts[d * 3 + 1] - qy, dz = pts[d * 3 + 2] - qz;

    int64_t al = ax * ax + ay * ay + az * az;
    int64_t bl = bx * bx + by * by + bz * bz;
    int64_t cl = cx * cx + cy * cy + cz * cz;
    int64_t dl = dx * dx + dy * dy + dz * dz;

    int64_t ab = ax * by - bx * ay;
    int64_t bc = bx * cy - cx * by;
    int64_t cd = cx * dy - dx * cy;
    int64_t da = dx * ay - ax * dy;
    int64_t ac = ax * cy - cx * ay;
    int64_t bd = bx * dy - dx * by;

    int64_t abc = az * bc - bz * ac + cz * ab;
    int64_t abd = az * bd + bz * da + dz * ab;
    int64_t acd = az * cd + cz * da + dz * ac;
    int64_t bcd = bz * cd - cz * bd + dz * bc;

    return dl * abc - cl * abd + bl * acd - al * bcd;
}

static inline int pack_face(int u, int v, int w) {
    int t;
    if (u > v) { t = u; u = v; v = t; }
    if (v > w) { t = v; v = w; w = t; }
    if (u > v) { t = u; u = v; v = t; }
    return u * 65536 + v * 256 + w;
}

static inline int pack_edge(int u, int v) {
    return (u < v) ? (u * 256 + v) : (v * 256 + u);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') return def_val;
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

static void gen_cloud(int64_t *pts, int cloud_idx) {
    int64_t s = 1337LL + (int64_t)cloud_idx * 7919LL;
    int idx = 0;
    for (int gz = 0; gz < GRID_Z; gz++) {
        for (int gy = 0; gy < GRID_Y; gy++) {
            for (int gx = 0; gx < GRID_X; gx++) {
                s = lcg_next(s);
                int64_t jx = s % 9LL;
                s = lcg_next(s);
                int64_t jy = s % 9LL;
                s = lcg_next(s);
                int64_t jz = s % 9LL;
                pts[idx * 3] = (int64_t)gx * 12LL + jx;
                pts[idx * 3 + 1] = (int64_t)gy * 12LL + jy;
                pts[idx * 3 + 2] = (int64_t)gz * 12LL + jz;
                idx++;
            }
        }
    }
    pts[NPTS * 3] = -120;       pts[NPTS * 3 + 1] = -120;       pts[NPTS * 3 + 2] = -120;
    pts[(NPTS + 1) * 3] = 520;  pts[(NPTS + 1) * 3 + 1] = -120; pts[(NPTS + 1) * 3 + 2] = -120;
    pts[(NPTS + 2) * 3] = -120; pts[(NPTS + 2) * 3 + 1] = 520;  pts[(NPTS + 2) * 3 + 2] = -120;
    pts[(NPTS + 3) * 3] = -120; pts[(NPTS + 3) * 3 + 1] = -120; pts[(NPTS + 3) * 3 + 2] = 520;
}

typedef struct {
    int ntet;
    int bw_flips;
    int q_flips;
    int n_verts;
    int n_edges;
    int n_faces;
    int euler;
    int64_t vol6;
} MeshRes;

static void bw_add_face(int *faces, int *fcnt, int *shared, int u, int v, int w) {
    int key = pack_face(u, v, w);
    int n = *fcnt;
    for (int i = 0; i < n; i++) {
        if (faces[i * 4 + 3] == key) {
            int last = n - 1;
            faces[i * 4]     = faces[last * 4];
            faces[i * 4 + 1] = faces[last * 4 + 1];
            faces[i * 4 + 2] = faces[last * 4 + 2];
            faces[i * 4 + 3] = faces[last * 4 + 3];
            *fcnt = last;
            *shared += 1;
            return;
        }
    }
    if (n < FCAP) {
        faces[n * 4]     = u;
        faces[n * 4 + 1] = v;
        faces[n * 4 + 2] = w;
        faces[n * 4 + 3] = key;
        *fcnt = n + 1;
    }
}

static void bowyer_watson_3d(const int64_t *pts, int *tets, int *faces,
                             int *out_ntet, int *out_flips) {
    tets[0] = NPTS;
    tets[1] = NPTS + 2;
    tets[2] = NPTS + 1;
    tets[3] = NPTS + 3;
    int ntet = 1;
    int bw_flips = 0;

    for (int p = 0; p < NPTS; p++) {
        int fcnt = 0;
        int shared = 0;
        int t = 0;
        while (t < ntet) {
            int a = tets[t * 4], b = tets[t * 4 + 1], c = tets[t * 4 + 2], d = tets[t * 4 + 3];
            if (insphere(pts, a, b, c, d, p) > 0) {
                bw_add_face(faces, &fcnt, &shared, a, b, c);
                bw_add_face(faces, &fcnt, &shared, a, c, d);
                bw_add_face(faces, &fcnt, &shared, a, d, b);
                bw_add_face(faces, &fcnt, &shared, b, d, c);
                ntet--;
                tets[t * 4]     = tets[ntet * 4];
                tets[t * 4 + 1] = tets[ntet * 4 + 1];
                tets[t * 4 + 2] = tets[ntet * 4 + 2];
                tets[t * 4 + 3] = tets[ntet * 4 + 3];
            } else {
                t++;
            }
        }
        for (int i = 0; i < fcnt; i++) {
            int u = faces[i * 4], v = faces[i * 4 + 1], w = faces[i * 4 + 2];
            int64_t o = orient3d(pts, u, v, w, p);
            if (o != 0 && ntet < TCAP) {
                tets[ntet * 4]     = u;
                tets[ntet * 4 + 1] = (o > 0) ? v : w;
                tets[ntet * 4 + 2] = (o > 0) ? w : v;
                tets[ntet * 4 + 3] = p;
                ntet++;
            }
        }
        bw_flips += shared;
    }

    int t = 0;
    while (t < ntet) {
        if (tets[t * 4] >= NPTS || tets[t * 4 + 1] >= NPTS ||
            tets[t * 4 + 2] >= NPTS || tets[t * 4 + 3] >= NPTS) {
            ntet--;
            tets[t * 4]     = tets[ntet * 4];
            tets[t * 4 + 1] = tets[ntet * 4 + 1];
            tets[t * 4 + 2] = tets[ntet * 4 + 2];
            tets[t * 4 + 3] = tets[ntet * 4 + 3];
        } else {
            t++;
        }
    }
    *out_ntet = ntet;
    *out_flips = bw_flips;
}

static int quality_flip_23(const int64_t *pts, int *tets, int *ht_f, int *used, int *io_ntet) {
    int ntet = *io_ntet;
    int q_flips = 0;
    for (int pass = 0; pass < 2; pass++) {
        for (int i = 0; i < HT_FACE_SZ * 3; i++) ht_f[i] = -1;
        for (int t = 0; t < ntet; t++) used[t] = 0;
        int init_ntet = ntet;
        for (int t = 0; t < init_ntet; t++) {
            if (used[t]) continue;
            int verts[4] = { tets[t * 4], tets[t * 4 + 1], tets[t * 4 + 2], tets[t * 4 + 3] };
            for (int f = 0; f < 4; f++) {
                if (used[t]) break;
                int opp = verts[f];
                int a = verts[(f + 1) & 3];
                int b = verts[(f + 2) & 3];
                int c = verts[(f + 3) & 3];
                int key = pack_face(a, b, c);
                int slot = (int)(((uint32_t)key * 2654435761u) & (uint32_t)(HT_FACE_SZ - 1));
                while (ht_f[slot * 3] != -1 && ht_f[slot * 3] != key) {
                    slot = (slot + 1) & (HT_FACE_SZ - 1);
                }
                if (ht_f[slot * 3] == -1) {
                    ht_f[slot * 3] = key;
                    ht_f[slot * 3 + 1] = t;
                    ht_f[slot * 3 + 2] = opp;
                } else {
                    int t1 = ht_f[slot * 3 + 1];
                    int d = ht_f[slot * 3 + 2];
                    if (!used[t1] && !used[t] && ntet < TCAP) {
                        int64_t v1 = orient3d(pts, a, b, c, d);
                        if (v1 < 0) { int tmp = b; b = c; c = tmp; v1 = -v1; }
                        int64_t v2 = orient3d(pts, a, c, b, opp);
                        if (v1 > 0 && v2 > 0) {
                            int64_t n1 = orient3d(pts, a, b, opp, d);
                            int64_t n2 = orient3d(pts, b, c, opp, d);
                            int64_t n3 = orient3d(pts, c, a, opp, d);
                            int64_t min_old = v1 < v2 ? v1 : v2;
                            int64_t min_new = n1 < n2 ? n1 : n2;
                            if (n3 < min_new) min_new = n3;
                            if (n1 > 0 && n2 > 0 && n3 > 0 && min_new > min_old) {
                                tets[t1 * 4] = a; tets[t1 * 4 + 1] = b;
                                tets[t1 * 4 + 2] = opp; tets[t1 * 4 + 3] = d;
                                tets[t * 4] = b; tets[t * 4 + 1] = c;
                                tets[t * 4 + 2] = opp; tets[t * 4 + 3] = d;
                                tets[ntet * 4] = c; tets[ntet * 4 + 1] = a;
                                tets[ntet * 4 + 2] = opp; tets[ntet * 4 + 3] = d;
                                used[t1] = 1; used[t] = 1; used[ntet] = 1;
                                ntet++;
                                q_flips++;
                            }
                        }
                    }
                }
            }
        }
    }
    *io_ntet = ntet;
    return q_flips;
}

static int ht_insert(int *ht, int mask, int key) {
    int slot = (int)(((uint32_t)key * 2654435761u) & (uint32_t)mask);
    while (ht[slot] != -1) {
        if (ht[slot] == key) return 0;
        slot = (slot + 1) & mask;
    }
    ht[slot] = key;
    return 1;
}

static void audit_topology(const int64_t *pts, const int *tets, int ntet,
                           int *vseen, int *ht_e, int *ht_f, MeshRes *res) {
    for (int i = 0; i < NPTS; i++) vseen[i] = 0;
    for (int i = 0; i < HT_EDGE_SZ; i++) ht_e[i] = -1;
    for (int i = 0; i < HT_FACE_SZ; i++) ht_f[i] = -1;

    int nv = 0, ne = 0, nf = 0;
    int64_t vol6 = 0;
    for (int t = 0; t < ntet; t++) {
        int a = tets[t * 4], b = tets[t * 4 + 1], c = tets[t * 4 + 2], d = tets[t * 4 + 3];
        vol6 += orient3d(pts, a, b, c, d);
        if (!vseen[a]) { vseen[a] = 1; nv++; }
        if (!vseen[b]) { vseen[b] = 1; nv++; }
        if (!vseen[c]) { vseen[c] = 1; nv++; }
        if (!vseen[d]) { vseen[d] = 1; nv++; }

        ne += ht_insert(ht_e, HT_EDGE_SZ - 1, pack_edge(a, b));
        ne += ht_insert(ht_e, HT_EDGE_SZ - 1, pack_edge(a, c));
        ne += ht_insert(ht_e, HT_EDGE_SZ - 1, pack_edge(a, d));
        ne += ht_insert(ht_e, HT_EDGE_SZ - 1, pack_edge(b, c));
        ne += ht_insert(ht_e, HT_EDGE_SZ - 1, pack_edge(b, d));
        ne += ht_insert(ht_e, HT_EDGE_SZ - 1, pack_edge(c, d));

        nf += ht_insert(ht_f, HT_FACE_SZ - 1, pack_face(a, b, c));
        nf += ht_insert(ht_f, HT_FACE_SZ - 1, pack_face(a, b, d));
        nf += ht_insert(ht_f, HT_FACE_SZ - 1, pack_face(a, c, d));
        nf += ht_insert(ht_f, HT_FACE_SZ - 1, pack_face(b, c, d));
    }
    res->n_verts = nv;
    res->n_edges = ne;
    res->n_faces = nf;
    res->euler = nv - ne + nf - ntet;
    res->vol6 = vol6;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int clouds = scale * 4;

    int64_t *pts = (int64_t *)malloc((size_t)((NPTS + 4) * 3) * sizeof(int64_t));
    int *tets = (int *)malloc((size_t)(TCAP * 4) * sizeof(int));
    int *faces = (int *)malloc((size_t)(FCAP * 4) * sizeof(int));
    int *ht_f = (int *)malloc((size_t)(HT_FACE_SZ * 3) * sizeof(int));
    int *used = (int *)malloc((size_t)TCAP * sizeof(int));
    int *vseen = (int *)malloc((size_t)NPTS * sizeof(int));
    int *ht_e = (int *)malloc((size_t)HT_EDGE_SZ * sizeof(int));

    if (!pts || !tets || !faces || !ht_f || !used || !vseen || !ht_e) {
        free(pts); free(tets); free(faces); free(ht_f); free(used); free(vseen); free(ht_e);
        return 1;
    }

    int64_t total_tets = 0, total_bw_flips = 0, total_q_flips = 0;
    int64_t total_euler = 0, total_vol6 = 0;
    uint64_t hash = FNV64_OFFSET;

    for (int c = 0; c < clouds; c++) {
        gen_cloud(pts, c);
        MeshRes res;
        bowyer_watson_3d(pts, tets, faces, &res.ntet, &res.bw_flips);
        res.q_flips = quality_flip_23(pts, tets, ht_f, used, &res.ntet);
        audit_topology(pts, tets, res.ntet, vseen, ht_e, ht_f, &res);

        total_tets += (int64_t)res.ntet;
        total_bw_flips += (int64_t)res.bw_flips;
        total_q_flips += (int64_t)res.q_flips;
        total_euler += (int64_t)res.euler;
        total_vol6 += res.vol6;

        hash = fnv64_u32(hash, (uint32_t)res.ntet);
        hash = fnv64_u32(hash, (uint32_t)res.bw_flips);
        hash = fnv64_u32(hash, (uint32_t)res.q_flips);
        hash = fnv64_u32(hash, (uint32_t)res.n_verts);
        hash = fnv64_u32(hash, (uint32_t)res.n_edges);
        hash = fnv64_u32(hash, (uint32_t)res.n_faces);
        hash = fnv64_u32(hash, (uint32_t)res.euler);
        hash = fnv64_u32(hash, (uint32_t)(res.vol6 & 0xFFFFFFFFLL));
        hash = fnv64_u32(hash, (uint32_t)((uint64_t)res.vol6 >> 32));
        for (int t = 0; t < res.ntet; t++) {
            hash = fnv64_u32(hash, (uint32_t)tets[t * 4]);
            hash = fnv64_u32(hash, (uint32_t)tets[t * 4 + 1]);
            hash = fnv64_u32(hash, (uint32_t)tets[t * 4 + 2]);
            hash = fnv64_u32(hash, (uint32_t)tets[t * 4 + 3]);
        }
    }

    printf("delaunay_tet_3d scale=%d clouds=%d npts=%d\n", scale, clouds, NPTS);
    printf("result tets=%lld bw_flips=%lld q_flips=%lld euler_sum=%lld vol6=%lld fnv64=%016llx\n",
           (long long)total_tets, (long long)total_bw_flips, (long long)total_q_flips,
           (long long)total_euler, (long long)total_vol6, (unsigned long long)hash);

    free(pts); free(tets); free(faces); free(ht_f); free(used); free(vseen); free(ht_e);
    return 0;
}
