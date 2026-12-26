/* 2D Bowyer-Watson Incremental Delaunay Triangulation + Lawson Edge-Flip
 * Circumcircle Verification Benchmark (C99 Reference).
 * Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BASE_ROUNDS 12
#define N_PTS 1024
#define TOTAL_VERTS (N_PTS + 3)
#define MAX_TRIS (N_PTS * 3 + 16)
#define MAX_CAVITY 256
#define MAX_QUEUE (MAX_TRIS * 4)
#define WALK_LIMIT 4096

static const double EPS_CIRC = 1.0e-9;

typedef struct {
    double px[TOTAL_VERTS];
    double py[TOTAL_VERTS];
    int tv[MAX_TRIS * 3];
    int adj[MAX_TRIS * 3];
    int alive[MAX_TRIS];
    int in_bad[MAX_TRIS];
    int free_stk[MAX_TRIS];
    int bad_list[MAX_CAVITY];
    int bnd_u[MAX_CAVITY];
    int bnd_v[MAX_CAVITY];
    int bnd_opp[MAX_CAVITY];
    int bnd_oe[MAX_CAVITY];
    int new_t[MAX_CAVITY];
    int v_tri[TOTAL_VERTS];
    int q_tri[MAX_QUEUE];
    int q_edge[MAX_QUEUE];
    int n_tris;
    int free_top;
    int last_tri;
    int stamp;
    int64_t walk_steps;
    int64_t walk_fallbacks;
    int64_t incircle_tests;
    int64_t cavity_tris_removed;
    int64_t bw_illegal_edges;
    int64_t perturb_flips;
    int64_t lawson_flips;
    int64_t post_illegal_edges;
} Mesh;

static inline int next3(int e) { return e == 2 ? 0 : e + 1; }
static inline int prev3(int e) { return e == 0 ? 2 : e - 1; }

static inline int64_t ri64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((s * 1664525U) + 1013904223U);
}

static inline double u20_unit(uint32_t s) {
    return (double)((s >> 12) & 0xFFFFFU) / 1048576.0;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline double orient2d(double ax, double ay, double bx, double by, double cx, double cy) {
    return ((bx - ax) * (cy - ay)) - ((by - ay) * (cx - ax));
}

static inline double incircle(double ax, double ay, double bx, double by,
                              double cx, double cy, double dx, double dy) {
    double adx = ax - dx;
    double ady = ay - dy;
    double bdx = bx - dx;
    double bdy = by - dy;
    double cdx = cx - dx;
    double cdy = cy - dy;
    double abdet = (adx * bdy) - (bdx * ady);
    double bcdet = (bdx * cdy) - (cdx * bdy);
    double cadet = (cdx * ady) - (adx * cdy);
    double alift = (adx * adx) + (ady * ady);
    double blift = (bdx * bdx) + (bdy * bdy);
    double clift = (cdx * cdx) + (cdy * cdy);
    return ((alift * bcdet) + (blift * cadet)) + (clift * abdet);
}

static int find_adj_edge(const Mesh *m, int t, int target) {
    int base = t * 3;
    if (m->adj[base] == target) return 0;
    if (m->adj[base + 1] == target) return 1;
    if (m->adj[base + 2] == target) return 2;
    return -1;
}

static void generate_points(Mesh *m, int round_idx) {
    uint32_t s = (uint32_t)(0x9E3779B9U ^ ((uint32_t)(round_idx + 1) * 2654435761U));
    int mode = round_idx & 3;
    for (int i = 0; i < N_PTS; i++) {
        double x = 0.0;
        double y = 0.0;
        if (mode == 0) {
            int gx = i & 31;
            int gy = i >> 5;
            s = lcg_next(s);
            double jx = u20_unit(s) - 0.5;
            s = lcg_next(s);
            double jy = u20_unit(s) - 0.5;
            x = (((double)gx - 15.5) * 6.0) + (jx * 4.75);
            y = (((double)gy - 15.5) * 6.0) + (jy * 4.75);
        } else if (mode == 1) {
            s = lcg_next(s);
            x = (u20_unit(s) * 200.0) - 100.0;
            s = lcg_next(s);
            y = (u20_unit(s) * 200.0) - 100.0;
        } else if (mode == 2) {
            int cid = i % 5;
            double cx = (double)((cid * 37) % 100 - 50);
            double cy = (double)((cid * 61) % 100 - 50);
            double sx = 0.0;
            double sy = 0.0;
            for (int k = 0; k < 4; k++) {
                s = lcg_next(s);
                sx += u20_unit(s);
                s = lcg_next(s);
                sy += u20_unit(s);
            }
            x = cx + ((sx - 2.0) * 18.0);
            y = cy + ((sy - 2.0) * 18.0);
        } else {
            int ring = (i & 15) + 1;
            double r = ((double)ring) * 5.5;
            s = lcg_next(s);
            double u = (u20_unit(s) * 2.0) - 1.0;
            s = lcg_next(s);
            double v = (u20_unit(s) * 2.0) - 1.0;
            double n2 = (u * u) + (v * v);
            if (n2 < 1.0e-6) {
                u = 1.0;
                v = 0.0;
                n2 = 1.0;
            }
            double inv = r / sqrt(n2);
            s = lcg_next(s);
            double jx = (u20_unit(s) - 0.5) * 1.25;
            s = lcg_next(s);
            double jy = (u20_unit(s) - 0.5) * 1.25;
            x = (u * inv) + jx;
            y = (v * inv) + jy;
        }
        double eps_x = (double)((i * 17 + round_idx * 31) % 97 - 48) * 1.0e-5;
        double eps_y = (double)((i * 29 + round_idx * 13) % 89 - 44) * 1.0e-5;
        m->px[i] = x + eps_x;
        m->py[i] = y + eps_y;
    }
    m->px[N_PTS] = -10000.0;
    m->py[N_PTS] = -10000.0;
    m->px[N_PTS + 1] = 30000.0;
    m->py[N_PTS + 1] = -10000.0;
    m->px[N_PTS + 2] = -10000.0;
    m->py[N_PTS + 2] = 30000.0;
}

static void init_super_triangle(Mesh *m) {
    for (int i = 0; i < MAX_TRIS; i++) {
        m->alive[i] = 0;
        m->in_bad[i] = 0;
    }
    m->tv[0] = N_PTS;
    m->tv[1] = N_PTS + 1;
    m->tv[2] = N_PTS + 2;
    m->adj[0] = -1;
    m->adj[1] = -1;
    m->adj[2] = -1;
    m->alive[0] = 1;
    m->n_tris = 1;
    m->free_top = 0;
    m->last_tri = 0;
    m->stamp = 0;
}

static int alloc_tri(Mesh *m) {
    if (m->free_top > 0) {
        m->free_top--;
        return m->free_stk[m->free_top];
    }
    int idx = m->n_tris;
    m->n_tris++;
    return idx;
}

static int locate_point(Mesh *m, int pid) {
    double qx = m->px[pid];
    double qy = m->py[pid];
    int curr = m->last_tri;
    if (curr < 0 || curr >= m->n_tris || m->alive[curr] == 0) {
        for (int t = 0; t < m->n_tris; t++) {
            if (m->alive[t] == 1) {
                curr = t;
                break;
            }
        }
    }
    for (int step = 0; step < WALK_LIMIT; step++) {
        m->walk_steps++;
        int base = curr * 3;
        int moved = 0;
        for (int e = 0; e < 3; e++) {
            int u = m->tv[base + next3(e)];
            int v = m->tv[base + prev3(e)];
            if (orient2d(m->px[u], m->py[u], m->px[v], m->py[v], qx, qy) < 0.0) {
                int nt = m->adj[base + e];
                if (nt >= 0 && m->alive[nt] == 1) {
                    curr = nt;
                    moved = 1;
                    break;
                }
            }
        }
        if (!moved) {
            return curr;
        }
    }
    m->walk_fallbacks++;
    for (int t = 0; t < m->n_tris; t++) {
        if (m->alive[t] == 0) continue;
        int base = t * 3;
        int a = m->tv[base];
        int b = m->tv[base + 1];
        int c = m->tv[base + 2];
        if (orient2d(m->px[a], m->py[a], m->px[b], m->py[b], qx, qy) >= 0.0 &&
            orient2d(m->px[b], m->py[b], m->px[c], m->py[c], qx, qy) >= 0.0 &&
            orient2d(m->px[c], m->py[c], m->px[a], m->py[a], qx, qy) >= 0.0) {
            return t;
        }
    }
    return curr;
}

static void insert_point_bw(Mesh *m, int pid) {
    int t0 = locate_point(m, pid);
    double qx = m->px[pid];
    double qy = m->py[pid];
    m->stamp++;
    int st = m->stamp;
    int bad_n = 0;
    m->in_bad[t0] = st;
    m->bad_list[bad_n++] = t0;

    int head = 0;
    while (head < bad_n) {
        int t = m->bad_list[head++];
        int base = t * 3;
        for (int e = 0; e < 3; e++) {
            int nt = m->adj[base + e];
            if (nt >= 0 && m->alive[nt] == 1 && m->in_bad[nt] != st) {
                int nb = nt * 3;
                int a = m->tv[nb];
                int b = m->tv[nb + 1];
                int c = m->tv[nb + 2];
                m->incircle_tests++;
                if (incircle(m->px[a], m->py[a], m->px[b], m->py[b],
                             m->px[c], m->py[c], qx, qy) > 0.0) {
                    m->in_bad[nt] = st;
                    if (bad_n < MAX_CAVITY) {
                        m->bad_list[bad_n++] = nt;
                    }
                }
            }
        }
    }

    int bnd_n = 0;
    for (int i = 0; i < bad_n; i++) {
        int t = m->bad_list[i];
        int base = t * 3;
        for (int e = 0; e < 3; e++) {
            int nt = m->adj[base + e];
            if (nt < 0 || m->in_bad[nt] != st) {
                m->bnd_u[bnd_n] = m->tv[base + next3(e)];
                m->bnd_v[bnd_n] = m->tv[base + prev3(e)];
                m->bnd_opp[bnd_n] = nt;
                m->bnd_oe[bnd_n] = nt >= 0 ? find_adj_edge(m, nt, t) : -1;
                bnd_n++;
            }
        }
    }

    m->cavity_tris_removed += (int64_t)bad_n;
    for (int i = 0; i < bad_n; i++) {
        int t = m->bad_list[i];
        m->alive[t] = 0;
        m->free_stk[m->free_top++] = t;
    }

    for (int i = 0; i < bnd_n; i++) {
        int nt = alloc_tri(m);
        int base = nt * 3;
        int u = m->bnd_u[i];
        int v = m->bnd_v[i];
        int opp = m->bnd_opp[i];
        int oe = m->bnd_oe[i];
        m->tv[base] = u;
        m->tv[base + 1] = v;
        m->tv[base + 2] = pid;
        m->adj[base] = -1;
        m->adj[base + 1] = -1;
        m->adj[base + 2] = opp;
        m->alive[nt] = 1;
        m->new_t[i] = nt;
        m->v_tri[u] = nt;
        if (opp >= 0 && oe >= 0) {
            m->adj[opp * 3 + oe] = nt;
        }
    }

    for (int i = 0; i < bnd_n; i++) {
        int tc = m->new_t[i];
        int tn = m->v_tri[m->bnd_v[i]];
        m->adj[tc * 3] = tn;
        m->adj[tn * 3 + 1] = tc;
    }

    if (bnd_n > 0) {
        m->last_tri = m->new_t[0];
    }
}

static void strip_super_triangles(Mesh *m) {
    for (int t = 0; t < m->n_tris; t++) {
        if (m->alive[t] == 0) continue;
        int base = t * 3;
        if (m->tv[base] >= N_PTS || m->tv[base + 1] >= N_PTS || m->tv[base + 2] >= N_PTS) {
            for (int e = 0; e < 3; e++) {
                int nt = m->adj[base + e];
                if (nt >= 0 && m->alive[nt] == 1) {
                    int oe = find_adj_edge(m, nt, t);
                    if (oe >= 0) {
                        m->adj[nt * 3 + oe] = -1;
                    }
                }
            }
            m->alive[t] = 0;
        }
    }
}

static int flip_edge(Mesh *m, int t1, int e1) {
    if (t1 < 0 || m->alive[t1] == 0) return 0;
    int b1 = t1 * 3;
    int t2 = m->adj[b1 + e1];
    if (t2 < 0 || m->alive[t2] == 0) return 0;
    int e2 = find_adj_edge(m, t2, t1);
    if (e2 < 0) return 0;
    int b2 = t2 * 3;

    int a = m->tv[b1 + e1];
    int b = m->tv[b1 + next3(e1)];
    int c = m->tv[b1 + prev3(e1)];
    int d = m->tv[b2 + e2];

    if (orient2d(m->px[a], m->py[a], m->px[b], m->py[b], m->px[d], m->py[d]) <= 1.0e-12) return 0;
    if (orient2d(m->px[a], m->py[a], m->px[d], m->py[d], m->px[c], m->py[c]) <= 1.0e-12) return 0;

    int n_ab = m->adj[b1 + prev3(e1)];
    int n_ca = m->adj[b1 + next3(e1)];
    int n_dc = m->adj[b2 + prev3(e2)];
    int n_bd = m->adj[b2 + next3(e2)];

    int oe_bd = n_bd >= 0 ? find_adj_edge(m, n_bd, t2) : -1;
    int oe_ca = n_ca >= 0 ? find_adj_edge(m, n_ca, t1) : -1;

    m->tv[b1] = a;
    m->tv[b1 + 1] = b;
    m->tv[b1 + 2] = d;
    m->adj[b1] = n_bd;
    m->adj[b1 + 1] = t2;
    m->adj[b1 + 2] = n_ab;

    m->tv[b2] = d;
    m->tv[b2 + 1] = c;
    m->tv[b2 + 2] = a;
    m->adj[b2] = n_ca;
    m->adj[b2 + 1] = t1;
    m->adj[b2 + 2] = n_dc;

    if (n_bd >= 0 && oe_bd >= 0) m->adj[n_bd * 3 + oe_bd] = t1;
    if (n_ca >= 0 && oe_ca >= 0) m->adj[n_ca * 3 + oe_ca] = t2;
    return 1;
}

static int64_t count_illegal_edges(Mesh *m) {
    int64_t illegal = 0;
    for (int t = 0; t < m->n_tris; t++) {
        if (m->alive[t] == 0) continue;
        int b1 = t * 3;
        int v0 = m->tv[b1];
        int v1 = m->tv[b1 + 1];
        int v2 = m->tv[b1 + 2];
        for (int e = 0; e < 3; e++) {
            int nt = m->adj[b1 + e];
            if (nt > t && m->alive[nt] == 1) {
                int ne = find_adj_edge(m, nt, t);
                if (ne >= 0) {
                    int d = m->tv[nt * 3 + ne];
                    m->incircle_tests++;
                    if (incircle(m->px[v0], m->py[v0], m->px[v1], m->py[v1],
                                 m->px[v2], m->py[v2], m->px[d], m->py[d]) > EPS_CIRC) {
                        illegal++;
                    }
                }
            }
        }
    }
    return illegal;
}

static void perturb_and_lawson_repair(Mesh *m) {
    int q_head = 0;
    int q_tail = 0;
    int seen_idx = 0;
    for (int t = 0; t < m->n_tris; t++) {
        if (m->alive[t] == 0) continue;
        int b1 = t * 3;
        for (int e = 0; e < 3; e++) {
            int nt = m->adj[b1 + e];
            if (nt > t && m->alive[nt] == 1) {
                seen_idx++;
                if ((seen_idx % 3) == 0) {
                    if (flip_edge(m, t, e)) {
                        m->perturb_flips++;
                        if (q_tail < MAX_QUEUE) {
                            m->q_tri[q_tail] = t;
                            m->q_edge[q_tail] = 1;
                            q_tail++;
                        }
                    }
                }
            }
        }
    }

    for (int t = 0; t < m->n_tris; t++) {
        if (m->alive[t] == 0) continue;
        int b1 = t * 3;
        for (int e = 0; e < 3; e++) {
            int nt = m->adj[b1 + e];
            if (nt > t && m->alive[nt] == 1 && q_tail < MAX_QUEUE) {
                m->q_tri[q_tail] = t;
                m->q_edge[q_tail] = e;
                q_tail++;
            }
        }
    }

    while (q_head != q_tail) {
        int t1 = m->q_tri[q_head];
        int e1 = m->q_edge[q_head];
        q_head++;
        if (q_head == MAX_QUEUE) q_head = 0;
        if (m->alive[t1] == 0) continue;
        int b1 = t1 * 3;
        int t2 = m->adj[b1 + e1];
        if (t2 < 0 || m->alive[t2] == 0) continue;
        int e2 = find_adj_edge(m, t2, t1);
        if (e2 < 0) continue;

        int v0 = m->tv[b1];
        int v1 = m->tv[b1 + 1];
        int v2 = m->tv[b1 + 2];
        int d = m->tv[t2 * 3 + e2];
        m->incircle_tests++;
        if (incircle(m->px[v0], m->py[v0], m->px[v1], m->py[v1],
                     m->px[v2], m->py[v2], m->px[d], m->py[d]) > EPS_CIRC) {
            if (flip_edge(m, t1, e1)) {
                m->lawson_flips++;
                int cand_t[4] = {t1, t1, t2, t2};
                int cand_e[4] = {0, 2, 0, 2};
                for (int k = 0; k < 4; k++) {
                    int next_tail = q_tail + 1;
                    if (next_tail == MAX_QUEUE) next_tail = 0;
                    if (next_tail != q_head) {
                        m->q_tri[q_tail] = cand_t[k];
                        m->q_edge[q_tail] = cand_e[k];
                        q_tail = next_tail;
                    }
                }
            }
        }
    }
}

typedef struct {
    int64_t active_tris;
    int64_t hull_edges;
    int64_t int_edges;
    int64_t euler_ok;
    double total_area;
    double quality_sum;
    uint64_t mesh_hash;
} RoundStats;

static RoundStats summarize_mesh(const Mesh *m, uint64_t h) {
    RoundStats rs;
    rs.active_tris = 0;
    rs.hull_edges = 0;
    rs.int_edges = 0;
    rs.total_area = 0.0;
    rs.quality_sum = 0.0;
    for (int t = 0; t < m->n_tris; t++) {
        if (m->alive[t] == 0) continue;
        rs.active_tris++;
        int b = t * 3;
        int a = m->tv[b];
        int c0 = m->tv[b + 1];
        int c1 = m->tv[b + 2];
        double area = 0.5 * orient2d(m->px[a], m->py[a], m->px[c0], m->py[c0],
                                     m->px[c1], m->py[c1]);
        double dx0 = m->px[c0] - m->px[a];
        double dy0 = m->py[c0] - m->py[a];
        double dx1 = m->px[c1] - m->px[c0];
        double dy1 = m->py[c1] - m->py[c0];
        double dx2 = m->px[a] - m->px[c1];
        double dy2 = m->py[a] - m->py[c1];
        double l2_sum = ((dx0 * dx0) + (dy0 * dy0)) + ((dx1 * dx1) + (dy1 * dy1)) +
                        ((dx2 * dx2) + (dy2 * dy2));
        double qual = l2_sum > 1.0e-18 ? (area / l2_sum) : 0.0;
        rs.total_area += area;
        rs.quality_sum += qual;

        for (int e = 0; e < 3; e++) {
            int nt = m->adj[b + e];
            if (nt < 0 || m->alive[nt] == 0) {
                rs.hull_edges++;
            } else if (nt > t) {
                rs.int_edges++;
            }
        }

        int r0 = a;
        int r1 = c0;
        int r2 = c1;
        if (c0 < r0 && c0 < c1) {
            r0 = c0;
            r1 = c1;
            r2 = a;
        } else if (c1 < r0 && c1 < c0) {
            r0 = c1;
            r1 = a;
            r2 = c0;
        }
        int64_t tri_sig = ((int64_t)r0 * 1048576LL) + ((int64_t)r1 * 1024LL) + (int64_t)r2;
        h = fnv64_step(h, tri_sig);
    }
    int64_t total_edges = rs.hull_edges + rs.int_edges;
    int64_t euler = (int64_t)N_PTS - total_edges + rs.active_tris;
    rs.euler_ok = (euler == 1 && (rs.hull_edges + 2 * rs.int_edges) == 3 * rs.active_tris) ? 1 : 0;
    h = fnv64_step(h, rs.active_tris);
    h = fnv64_step(h, rs.hull_edges);
    h = fnv64_step(h, rs.int_edges);
    h = fnv64_step(h, ri64(rs.total_area * 100.0));
    h = fnv64_step(h, ri64(rs.quality_sum * 10000.0));
    rs.mesh_hash = h;
    return rs;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int rounds = BASE_ROUNDS * scale;
    Mesh *m = (Mesh *)calloc(1, sizeof(Mesh));
    if (!m) return 1;

    uint64_t fnv = 14695981039346656037ULL;
    int64_t sum_tris = 0;
    int64_t sum_hull = 0;
    int64_t sum_int = 0;
    int64_t euler_pass = 0;
    double sum_area = 0.0;
    double sum_qual = 0.0;

    for (int r = 0; r < rounds; r++) {
        generate_points(m, r);
        init_super_triangle(m);
        for (int p = 0; p < N_PTS; p++) {
            insert_point_bw(m, p);
        }
        strip_super_triangles(m);
        m->bw_illegal_edges += count_illegal_edges(m);
        perturb_and_lawson_repair(m);
        m->post_illegal_edges += count_illegal_edges(m);
        RoundStats rs = summarize_mesh(m, fnv);
        fnv = rs.mesh_hash;
        sum_tris += rs.active_tris;
        sum_hull += rs.hull_edges;
        sum_int += rs.int_edges;
        euler_pass += rs.euler_ok;
        sum_area += rs.total_area;
        sum_qual += rs.quality_sum;
    }

    printf("geom_bowyer_watson_2d scale=%d rounds=%d pts=%d tris=%lld hull_edges=%lld int_edges=%lld euler_ok=%lld/%d\n",
           scale, rounds, N_PTS, (long long)sum_tris, (long long)sum_hull,
           (long long)sum_int, (long long)euler_pass, rounds);
    printf("stats walk_steps=%lld fallbacks=%lld incircle=%lld cavity_rm=%lld bw_illegal=%lld perturb_flips=%lld lawson_flips=%lld post_illegal=%lld\n",
           (long long)m->walk_steps, (long long)m->walk_fallbacks, (long long)m->incircle_tests,
           (long long)m->cavity_tris_removed, (long long)m->bw_illegal_edges,
           (long long)m->perturb_flips, (long long)m->lawson_flips,
           (long long)m->post_illegal_edges);
    printf("result area_e2=%lld qual_e4=%lld fnv64=%016llx\n",
           (long long)ri64(sum_area * 100.0), (long long)ri64(sum_qual * 10000.0),
           (unsigned long long)fnv);

    free(m);
    return 0;
}
