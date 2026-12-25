/*
 * A* Search + Simple Stupid Funnel Path Smoothing Benchmark (C99 Reference).
 *
 * 2048-polygon triangulated navmesh (32x32 jittered quad mesh with room-baffle
 * obstacle edges), binary min-heap A* corridor search, Simple Stupid Funnel
 * Algorithm (SSFA) string-pulling, 128 origin-destination queries across
 * deterministic rounds, and 64-bit FNV-1a checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GRID_NX 32
#define GRID_NY 32
#define VERT_NX (GRID_NX + 1)
#define VERT_NY (GRID_NY + 1)
#define N_VERTS (VERT_NX * VERT_NY)
#define N_QUADS (GRID_NX * GRID_NY)
#define N_POLYS (N_QUADS * 2)
#define N_QUERIES 128
#define N_ROUNDS 48
#define HEAP_CAP (N_POLYS * 4)

static uint64_t fnv64_byte(uint64_t h, uint64_t b) {
    h ^= (b & 0xffULL);
    return h * 0x100000001b3ULL;
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int i = 0; i < 8; i++) {
        h = fnv64_byte(h, (u >> (i * 8)) & 0xffULL);
    }
    return h;
}

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((((uint64_t)s * 1664525ULL) + 1013904223ULL) & 0xffffffffULL);
}

static double lcg_unit_signed(uint32_t s) {
    double u = (double)(s / 256U) / 16777216.0;
    return 2.0 * u - 1.0;
}

static double dist2d(double x0, double y0, double x1, double y1) {
    double dx = x1 - x0;
    double dy = y1 - y0;
    double d2 = dx * dx + dy * dy;
    return sqrt(d2);
}

static double triarea2(double ax, double ay, double bx, double by, double cx, double cy) {
    double p1 = (bx - ax) * (cy - ay);
    double p2 = (cx - ax) * (by - ay);
    return p1 - p2;
}

static int64_t round_e6(double x) {
    return (int64_t)(x * 1.0e6 + 0.5);
}

static int is_ew_blocked(int qx, int qy) {
    if (qx != 3 && qx != 7 && qx != 11 && qx != 15 && qx != 19 && qx != 23 && qx != 27) {
        return 0;
    }
    int band = qx / 4;
    if ((band % 2) == 0) {
        if (qy == 4 || qy == 5 || qy == 18 || qy == 19 || qy == 29 || qy == 30) {
            return 0;
        }
    } else {
        if (qy == 1 || qy == 2 || qy == 12 || qy == 13 || qy == 24 || qy == 25) {
            return 0;
        }
    }
    return 1;
}

static int is_ns_blocked(int qx, int qy) {
    if (qy != 5 && qy != 11 && qy != 17 && qy != 23 && qy != 28) {
        return 0;
    }
    int rem = (qx + qy) % 4;
    if (rem == 0 || rem == 1) {
        return 0;
    }
    return 1;
}

typedef struct {
    double vx[N_VERTS];
    double vy[N_VERTS];
    int tri_v[N_POLYS * 3];
    int tri_adj[N_POLYS * 3];
    double tri_cost[N_POLYS * 3];
    double cx[N_POLYS];
    double cy[N_POLYS];
} NavMesh;

static void build_navmesh(NavMesh *mesh) {
    uint32_t seed = 2463534242U;
    for (int gy = 0; gy < VERT_NY; gy++) {
        for (int gx = 0; gx < VERT_NX; gx++) {
            int id = gy * VERT_NX + gx;
            double jx = 0.0;
            double jy = 0.0;
            if (gx > 0 && gx < GRID_NX && gy > 0 && gy < GRID_NY) {
                seed = lcg_next(seed);
                jx = 2.6 * lcg_unit_signed(seed);
                seed = lcg_next(seed);
                jy = 2.6 * lcg_unit_signed(seed);
            }
            mesh->vx[id] = (double)gx * 10.0 + jx;
            mesh->vy[id] = (double)gy * 10.0 + jy;
        }
    }

    for (int qy = 0; qy < GRID_NY; qy++) {
        for (int qx = 0; qx < GRID_NX; qx++) {
            int q = qy * GRID_NX + qx;
            int v00 = qy * VERT_NX + qx;
            int v10 = qy * VERT_NX + (qx + 1);
            int v11 = (qy + 1) * VERT_NX + (qx + 1);
            int v01 = (qy + 1) * VERT_NX + qx;

            int t0 = 2 * q;
            mesh->tri_v[t0 * 3 + 0] = v00;
            mesh->tri_v[t0 * 3 + 1] = v10;
            mesh->tri_v[t0 * 3 + 2] = v11;

            int s_adj = (qy > 0 && !is_ns_blocked(qx, qy - 1))
                            ? (2 * ((qy - 1) * GRID_NX + qx) + 1)
                            : -1;
            int e_adj = (qx < GRID_NX - 1 && !is_ew_blocked(qx, qy))
                            ? (2 * (qy * GRID_NX + (qx + 1)) + 1)
                            : -1;
            mesh->tri_adj[t0 * 3 + 0] = s_adj;
            mesh->tri_adj[t0 * 3 + 1] = e_adj;
            mesh->tri_adj[t0 * 3 + 2] = t0 + 1;

            int t1 = 2 * q + 1;
            mesh->tri_v[t1 * 3 + 0] = v00;
            mesh->tri_v[t1 * 3 + 1] = v11;
            mesh->tri_v[t1 * 3 + 2] = v01;

            int n_adj = (qy < GRID_NY - 1 && !is_ns_blocked(qx, qy))
                            ? (2 * ((qy + 1) * GRID_NX + qx))
                            : -1;
            int w_adj = (qx > 0 && !is_ew_blocked(qx - 1, qy))
                            ? (2 * (qy * GRID_NX + (qx - 1)))
                            : -1;
            mesh->tri_adj[t1 * 3 + 0] = t0;
            mesh->tri_adj[t1 * 3 + 1] = n_adj;
            mesh->tri_adj[t1 * 3 + 2] = w_adj;
        }
    }

    for (int t = 0; t < N_POLYS; t++) {
        int a = mesh->tri_v[t * 3 + 0];
        int b = mesh->tri_v[t * 3 + 1];
        int c = mesh->tri_v[t * 3 + 2];
        mesh->cx[t] = (mesh->vx[a] + mesh->vx[b] + mesh->vx[c]) / 3.0;
        mesh->cy[t] = (mesh->vy[a] + mesh->vy[b] + mesh->vy[c]) / 3.0;
    }

    for (int t = 0; t < N_POLYS; t++) {
        for (int e = 0; e < 3; e++) {
            int nb = mesh->tri_adj[t * 3 + e];
            if (nb >= 0) {
                mesh->tri_cost[t * 3 + e] =
                    dist2d(mesh->cx[t], mesh->cy[t], mesh->cx[nb], mesh->cy[nb]);
            } else {
                mesh->tri_cost[t * 3 + e] = 0.0;
            }
        }
    }
}

typedef struct {
    double heap_f[HEAP_CAP];
    int heap_id[HEAP_CAP];
    int heap_len;
    double g_score[N_POLYS];
    int parent[N_POLYS];
    int open_stamp[N_POLYS];
    int closed_stamp[N_POLYS];
    int rev_corr[N_POLYS];
    int corr[N_POLYS];
    double port_lx[N_POLYS + 2];
    double port_ly[N_POLYS + 2];
    double port_rx[N_POLYS + 2];
    double port_ry[N_POLYS + 2];
    double path_x[N_POLYS + 2];
    double path_y[N_POLYS + 2];
    int stamp;
} SearchBuf;

static int heap_less(double f1, int id1, double f2, int id2) {
    return (f1 < f2) || (f1 == f2 && id1 < id2);
}

static void heap_push(SearchBuf *sb, double f, int id) {
    int i = sb->heap_len;
    sb->heap_len = i + 1;
    while (i > 0) {
        int p = (i - 1) / 2;
        if (heap_less(f, id, sb->heap_f[p], sb->heap_id[p])) {
            sb->heap_f[i] = sb->heap_f[p];
            sb->heap_id[i] = sb->heap_id[p];
            i = p;
        } else {
            break;
        }
    }
    sb->heap_f[i] = f;
    sb->heap_id[i] = id;
}

static int heap_pop(SearchBuf *sb) {
    int top = sb->heap_id[0];
    int n = sb->heap_len - 1;
    sb->heap_len = n;
    if (n > 0) {
        double f = sb->heap_f[n];
        int id = sb->heap_id[n];
        int i = 0;
        while (1) {
            int l = 2 * i + 1;
            if (l >= n) {
                break;
            }
            int r = l + 1;
            int best = l;
            if (r < n && heap_less(sb->heap_f[r], sb->heap_id[r], sb->heap_f[l], sb->heap_id[l])) {
                best = r;
            }
            if (heap_less(sb->heap_f[best], sb->heap_id[best], f, id)) {
                sb->heap_f[i] = sb->heap_f[best];
                sb->heap_id[i] = sb->heap_id[best];
                i = best;
            } else {
                break;
            }
        }
        sb->heap_f[i] = f;
        sb->heap_id[i] = id;
    }
    return top;
}

static int run_astar(const NavMesh *mesh, SearchBuf *sb, int start_t, int goal_t, int *out_exp) {
    sb->stamp += 1;
    int st = sb->stamp;
    sb->heap_len = 0;

    sb->open_stamp[start_t] = st;
    sb->g_score[start_t] = 0.0;
    sb->parent[start_t] = -1;
    double gx = mesh->cx[goal_t];
    double gy = mesh->cy[goal_t];
    double h0 = dist2d(mesh->cx[start_t], mesh->cy[start_t], gx, gy);
    heap_push(sb, h0, start_t);

    int expanded = 0;
    int found = 0;

    while (sb->heap_len > 0) {
        int u = heap_pop(sb);
        if (sb->closed_stamp[u] == st) {
            continue;
        }
        sb->closed_stamp[u] = st;
        expanded += 1;
        if (u == goal_t) {
            found = 1;
            break;
        }
        double gu = sb->g_score[u];
        int base = u * 3;
        for (int e = 0; e < 3; e++) {
            int nb = mesh->tri_adj[base + e];
            if (nb >= 0 && sb->closed_stamp[nb] != st) {
                double ng = gu + mesh->tri_cost[base + e];
                if (sb->open_stamp[nb] != st || ng < sb->g_score[nb]) {
                    sb->open_stamp[nb] = st;
                    sb->g_score[nb] = ng;
                    sb->parent[nb] = u;
                    double h = dist2d(mesh->cx[nb], mesh->cy[nb], gx, gy);
                    heap_push(sb, ng + h, nb);
                }
            }
        }
    }

    *out_exp = expanded;
    if (!found) {
        return 0;
    }

    int rlen = 0;
    int cur = goal_t;
    while (cur >= 0) {
        sb->rev_corr[rlen] = cur;
        rlen += 1;
        cur = sb->parent[cur];
    }
    for (int i = 0; i < rlen; i++) {
        sb->corr[i] = sb->rev_corr[rlen - 1 - i];
    }
    return rlen;
}

static int run_funnel(
    const NavMesh *mesh,
    SearchBuf *sb,
    int corr_len,
    double sx,
    double sy,
    double gx,
    double gy
) {
    int n_portals = corr_len + 1;
    sb->port_lx[0] = sx;
    sb->port_ly[0] = sy;
    sb->port_rx[0] = sx;
    sb->port_ry[0] = sy;

    for (int k = 0; k < corr_len - 1; k++) {
        int t = sb->corr[k];
        int tn = sb->corr[k + 1];
        int edge = 0;
        if (mesh->tri_adj[t * 3 + 1] == tn) {
            edge = 1;
        } else if (mesh->tri_adj[t * 3 + 2] == tn) {
            edge = 2;
        }
        int vr = mesh->tri_v[t * 3 + edge];
        int vl = mesh->tri_v[t * 3 + ((edge + 1) % 3)];
        sb->port_lx[k + 1] = mesh->vx[vl];
        sb->port_ly[k + 1] = mesh->vy[vl];
        sb->port_rx[k + 1] = mesh->vx[vr];
        sb->port_ry[k + 1] = mesh->vy[vr];
    }

    sb->port_lx[n_portals - 1] = gx;
    sb->port_ly[n_portals - 1] = gy;
    sb->port_rx[n_portals - 1] = gx;
    sb->port_ry[n_portals - 1] = gy;

    int plen = 0;
    sb->path_x[plen] = sx;
    sb->path_y[plen] = sy;
    plen += 1;

    double apex_x = sx;
    double apex_y = sy;
    double left_x = sx;
    double left_y = sy;
    double right_x = sx;
    double right_y = sy;
    int apex_idx = 0;
    int left_idx = 0;
    int right_idx = 0;

    int i = 1;
    while (i < n_portals) {
        double lx = sb->port_lx[i];
        double ly = sb->port_ly[i];
        double rx = sb->port_rx[i];
        double ry = sb->port_ry[i];
        int restarted = 0;

        if (triarea2(apex_x, apex_y, right_x, right_y, rx, ry) >= 0.0) {
            if ((apex_x == right_x && apex_y == right_y) ||
                triarea2(apex_x, apex_y, left_x, left_y, rx, ry) < 0.0) {
                right_x = rx;
                right_y = ry;
                right_idx = i;
            } else {
                if (sb->path_x[plen - 1] != left_x || sb->path_y[plen - 1] != left_y) {
                    sb->path_x[plen] = left_x;
                    sb->path_y[plen] = left_y;
                    plen += 1;
                }
                apex_x = left_x;
                apex_y = left_y;
                apex_idx = left_idx;
                left_x = apex_x;
                left_y = apex_y;
                right_x = apex_x;
                right_y = apex_y;
                left_idx = apex_idx;
                right_idx = apex_idx;
                i = apex_idx + 1;
                restarted = 1;
            }
        }

        if (!restarted) {
            if (triarea2(apex_x, apex_y, left_x, left_y, lx, ly) <= 0.0) {
                if ((apex_x == left_x && apex_y == left_y) ||
                    triarea2(apex_x, apex_y, right_x, right_y, lx, ly) > 0.0) {
                    left_x = lx;
                    left_y = ly;
                    left_idx = i;
                } else {
                    if (sb->path_x[plen - 1] != right_x || sb->path_y[plen - 1] != right_y) {
                        sb->path_x[plen] = right_x;
                        sb->path_y[plen] = right_y;
                        plen += 1;
                    }
                    apex_x = right_x;
                    apex_y = right_y;
                    apex_idx = right_idx;
                    left_x = apex_x;
                    left_y = apex_y;
                    right_x = apex_x;
                    right_y = apex_y;
                    left_idx = apex_idx;
                    right_idx = apex_idx;
                    i = apex_idx + 1;
                    restarted = 1;
                }
            }
            if (!restarted) {
                i += 1;
            }
        }
    }

    if (sb->path_x[plen - 1] != gx || sb->path_y[plen - 1] != gy) {
        sb->path_x[plen] = gx;
        sb->path_y[plen] = gy;
        plen += 1;
    }
    return plen;
}

static void bary_point(
    const NavMesh *mesh,
    int t,
    double w0,
    double w1,
    double *ox,
    double *oy
) {
    double w2 = 1.0 - w0 - w1;
    int a = mesh->tri_v[t * 3 + 0];
    int b = mesh->tri_v[t * 3 + 1];
    int c = mesh->tri_v[t * 3 + 2];
    *ox = w0 * mesh->vx[a] + w1 * mesh->vx[b] + w2 * mesh->vx[c];
    *oy = w0 * mesh->vy[a] + w1 * mesh->vy[b] + w2 * mesh->vy[c];
}

int main(void) {
    NavMesh *mesh = (NavMesh *)calloc(1, sizeof(NavMesh));
    SearchBuf *sb = (SearchBuf *)calloc(1, sizeof(SearchBuf));
    if (!mesh || !sb) {
        return 1;
    }

    build_navmesh(mesh);

    int q_src[N_QUERIES];
    int q_dst[N_QUERIES];
    uint32_t qseed = 987654321U;
    for (int q = 0; q < N_QUERIES; q++) {
        qseed = lcg_next(qseed);
        int s_tri = (int)((qseed / 256U) % (uint32_t)N_POLYS);
        qseed = lcg_next(qseed);
        int d_tri = (int)((qseed / 256U) % (uint32_t)N_POLYS);
        if (d_tri == s_tri) {
            d_tri = (d_tri + 73) % N_POLYS;
        }
        q_src[q] = s_tri;
        q_dst[q] = d_tri;
    }

    int64_t total_expanded = 0;
    int64_t total_waypoints = 0;
    double total_length = 0.0;
    uint64_t h = 0xcbf29ce484222325ULL;

    for (int r = 0; r < N_ROUNDS; r++) {
        int shift = (r * 37) % N_POLYS;
        double w0 = 0.20 + 0.01 * (double)(r % 16);
        double w1 = 0.25 + 0.01 * (double)((r * 3) % 16);
        for (int q = 0; q < N_QUERIES; q++) {
            int s_tri = (q_src[q] + shift) % N_POLYS;
            int d_tri = (q_dst[q] + shift * 3) % N_POLYS;
            if (d_tri == s_tri) {
                d_tri = (d_tri + 19) % N_POLYS;
            }
            double sx = 0.0;
            double sy = 0.0;
            double gx = 0.0;
            double gy = 0.0;
            bary_point(mesh, s_tri, w0, w1, &sx, &sy);
            bary_point(mesh, d_tri, w1, w0, &gx, &gy);

            int exp_q = 0;
            int corr_len = run_astar(mesh, sb, s_tri, d_tri, &exp_q);
            total_expanded += (int64_t)exp_q;

            int plen = run_funnel(mesh, sb, corr_len, sx, sy, gx, gy);
            total_waypoints += (int64_t)plen;

            double qlen = 0.0;
            for (int k = 0; k < plen - 1; k++) {
                qlen += dist2d(sb->path_x[k], sb->path_y[k], sb->path_x[k + 1], sb->path_y[k + 1]);
            }
            total_length += qlen;

            h = fnv64_i64(h, (int64_t)exp_q);
            h = fnv64_i64(h, (int64_t)plen);
            h = fnv64_i64(h, round_e6(qlen));
        }
    }

    int64_t total_len_e6 = round_e6(total_length);
    printf(
        "bench=astar_navmesh_funnel polys=%d queries=%d rounds=%d waypoints=%lld "
        "nodes_expanded=%lld path_length_e6=%lld fnv64=%016llx\n",
        N_POLYS,
        N_QUERIES,
        N_ROUNDS,
        (long long)total_waypoints,
        (long long)total_expanded,
        (long long)total_len_e6,
        (unsigned long long)h
    );

    free(sb);
    free(mesh);
    return 0;
}
