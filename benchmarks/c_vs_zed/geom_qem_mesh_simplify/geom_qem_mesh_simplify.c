/* Garland-Heckbert Quadric Error Metrics (QEM) Half-Edge Triangle Mesh Decimation
 * with Binary Min-Heap Priority Queue (C99 Reference).
 * Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define NU 48
#define NV 32
#define NVERTS (NU * NV)
#define NFACES (NU * NV * 2)
#define NHE (NFACES * 3)
#define TARGET_FACES 768
#define TRIALS_PER_SCALE 6
#define HCAP 32768
#define MAX_RING 64

static const double PI_V = 3.14159265358979323846;

typedef struct {
    double cost;
    double px, py, pz;
} CollapseEval;

typedef struct {
    double vpos[NVERTS * 3];
    double vq[NVERTS * 10];
    int32_t v_he[NVERTS];
    int32_t v_alive[NVERTS];
    int32_t v_ver[NVERTS];

    int32_t he_orig[NHE];
    int32_t he_twin[NHE];
    int32_t he_next[NHE];
    int32_t he_face[NHE];

    int32_t f_alive[NFACES];

    double h_cost[HCAP];
    double h_px[HCAP];
    double h_py[HCAP];
    double h_pz[HCAP];
    int32_t h_eid[HCAP];
    int32_t h_he[HCAP];
    int32_t h_u[HCAP];
    int32_t h_v[HCAP];
    int32_t h_vu[HCAP];
    int32_t h_vv[HCAP];
    int32_t h_len;
    int32_t next_eid;

    int32_t ring_u[MAX_RING];
    int32_t ring_v[MAX_RING];
    int32_t v_out[MAX_RING];
} Mesh;

static inline int64_t ri64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static inline double fsin(double x) {
    double tp = 2.0 * PI_V;
    double hp = 0.5 * PI_V;
    double r0 = x - (double)ri64(x / tp) * tp;
    double r = r0 > hp ? PI_V - r0 : (r0 < -hp ? -PI_V - r0 : r0);
    double r2 = r * r;
    return r * (1.0 - r2 / 6.0 * (1.0 - r2 / 20.0 * (1.0 - r2 / 42.0 * (1.0 - r2 / 72.0))));
}

static inline double fcos(double x) {
    return fsin(x + 0.5 * PI_V);
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 0x7fffffffLL;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline double eval_quadric(const double q[10], double x, double y, double z) {
    double v = q[0] * x * x + 2.0 * q[1] * x * y + 2.0 * q[2] * x * z + 2.0 * q[3] * x +
               q[4] * y * y + 2.0 * q[5] * y * z + 2.0 * q[6] * y + q[7] * z * z +
               2.0 * q[8] * z + q[9];
    return v < 0.0 ? 0.0 : v;
}

static CollapseEval eval_edge_collapse(const Mesh *m, int32_t u, int32_t v) {
    double q[10];
    int32_t qu = u * 10;
    int32_t qv = v * 10;
    for (int k = 0; k < 10; k++) {
        q[k] = m->vq[qu + k] + m->vq[qv + k];
    }
    double ux = m->vpos[u * 3 + 0];
    double uy = m->vpos[u * 3 + 1];
    double uz = m->vpos[u * 3 + 2];
    double vx = m->vpos[v * 3 + 0];
    double vy = m->vpos[v * 3 + 1];
    double vz = m->vpos[v * 3 + 2];
    double mx = 0.5 * (ux + vx);
    double my = 0.5 * (uy + vy);
    double mz = 0.5 * (uz + vz);
    double dx = vx - ux;
    double dy = vy - uy;
    double dz = vz - uz;
    double elen2 = dx * dx + dy * dy + dz * dz;

    double c00 = q[4] * q[7] - q[5] * q[5];
    double c01 = q[2] * q[5] - q[1] * q[7];
    double c02 = q[1] * q[5] - q[2] * q[4];
    double det = q[0] * c00 + q[1] * c01 + q[2] * c02;
    double abs_det = det < 0.0 ? -det : det;

    if (abs_det > 1.0e-12) {
        double c11 = q[0] * q[7] - q[2] * q[2];
        double c12 = q[1] * q[2] - q[0] * q[5];
        double c22 = q[0] * q[4] - q[1] * q[1];
        double inv = 1.0 / det;
        double rx = -q[3];
        double ry = -q[6];
        double rz = -q[8];
        double px = (c00 * rx + c01 * ry + c02 * rz) * inv;
        double py = (c01 * rx + c11 * ry + c12 * rz) * inv;
        double pz = (c02 * rx + c12 * ry + c22 * rz) * inv;
        double ox = px - mx;
        double oy = py - my;
        double oz = pz - mz;
        double off2 = ox * ox + oy * oy + oz * oz;
        if (off2 <= 4.0 * elen2 + 1.0e-12) {
            CollapseEval res;
            res.cost = eval_quadric(q, px, py, pz);
            res.px = px;
            res.py = py;
            res.pz = pz;
            return res;
        }
    }

    double cm = eval_quadric(q, mx, my, mz);
    double cu = eval_quadric(q, ux, uy, uz);
    double cv = eval_quadric(q, vx, vy, vz);
    CollapseEval res;
    if (cm <= cu && cm <= cv) {
        res.cost = cm;
        res.px = mx;
        res.py = my;
        res.pz = mz;
    } else if (cu <= cv) {
        res.cost = cu;
        res.px = ux;
        res.py = uy;
        res.pz = uz;
    } else {
        res.cost = cv;
        res.px = vx;
        res.py = vy;
        res.pz = vz;
    }
    return res;
}

static inline int heap_less(const Mesh *m, int32_t a, int32_t b) {
    if (m->h_cost[a] < m->h_cost[b]) return 1;
    if (m->h_cost[a] > m->h_cost[b]) return 0;
    return m->h_eid[a] < m->h_eid[b];
}

static inline void heap_copy(Mesh *m, int32_t dst, int32_t src) {
    m->h_cost[dst] = m->h_cost[src];
    m->h_px[dst] = m->h_px[src];
    m->h_py[dst] = m->h_py[src];
    m->h_pz[dst] = m->h_pz[src];
    m->h_eid[dst] = m->h_eid[src];
    m->h_he[dst] = m->h_he[src];
    m->h_u[dst] = m->h_u[src];
    m->h_v[dst] = m->h_v[src];
    m->h_vu[dst] = m->h_vu[src];
    m->h_vv[dst] = m->h_vv[src];
}

static void heap_push(Mesh *m, int32_t he, int32_t u, int32_t v, CollapseEval ev) {
    if (m->h_len >= HCAP) return;
    int32_t idx = m->h_len;
    m->h_len = idx + 1;
    int32_t eid = m->next_eid;
    m->next_eid = eid + 1;
    int32_t vu = m->v_ver[u];
    int32_t vv = m->v_ver[v];

    while (idx > 0) {
        int32_t p = (idx - 1) >> 1;
        if (ev.cost < m->h_cost[p] || (ev.cost == m->h_cost[p] && eid < m->h_eid[p])) {
            heap_copy(m, idx, p);
            idx = p;
        } else {
            break;
        }
    }
    m->h_cost[idx] = ev.cost;
    m->h_px[idx] = ev.px;
    m->h_py[idx] = ev.py;
    m->h_pz[idx] = ev.pz;
    m->h_eid[idx] = eid;
    m->h_he[idx] = he;
    m->h_u[idx] = u;
    m->h_v[idx] = v;
    m->h_vu[idx] = vu;
    m->h_vv[idx] = vv;
}

static void heap_pop_sift(Mesh *m) {
    int32_t n = m->h_len - 1;
    m->h_len = n;
    if (n <= 0) return;
    double cost = m->h_cost[n];
    double px = m->h_px[n];
    double py = m->h_py[n];
    double pz = m->h_pz[n];
    int32_t eid = m->h_eid[n];
    int32_t he = m->h_he[n];
    int32_t u = m->h_u[n];
    int32_t v = m->h_v[n];
    int32_t vu = m->h_vu[n];
    int32_t vv = m->h_vv[n];

    int32_t idx = 0;
    while (1) {
        int32_t l = idx * 2 + 1;
        if (l >= n) break;
        int32_t r = l + 1;
        int32_t best = l;
        if (r < n && heap_less(m, r, l)) best = r;
        if (m->h_cost[best] < cost || (m->h_cost[best] == cost && m->h_eid[best] < eid)) {
            heap_copy(m, idx, best);
            idx = best;
        } else {
            break;
        }
    }
    m->h_cost[idx] = cost;
    m->h_px[idx] = px;
    m->h_py[idx] = py;
    m->h_pz[idx] = pz;
    m->h_eid[idx] = eid;
    m->h_he[idx] = he;
    m->h_u[idx] = u;
    m->h_v[idx] = v;
    m->h_vu[idx] = vu;
    m->h_vv[idx] = vv;
}

static int32_t vertex_degree(const Mesh *m, int32_t v) {
    int32_t h0 = m->v_he[v];
    if (h0 < 0) return 0;
    int32_t h = h0;
    int32_t deg = 0;
    while (deg < MAX_RING) {
        deg++;
        h = m->he_next[m->he_twin[h]];
        if (h == h0) break;
    }
    return deg;
}

static int32_t collect_ring_neighbors(const Mesh *m, int32_t v, int32_t *out_nb) {
    int32_t h0 = m->v_he[v];
    if (h0 < 0) return 0;
    int32_t h = h0;
    int32_t cnt = 0;
    while (cnt < MAX_RING) {
        out_nb[cnt] = m->he_orig[m->he_twin[h]];
        cnt++;
        h = m->he_next[m->he_twin[h]];
        if (h == h0) break;
    }
    return cnt;
}

static int check_ring_flips(const Mesh *m, int32_t center, int32_t f0, int32_t f1,
                            double px, double py, double pz) {
    int32_t h0 = m->v_he[center];
    int32_t h = h0;
    double cx = m->vpos[center * 3 + 0];
    double cy = m->vpos[center * 3 + 1];
    double cz = m->vpos[center * 3 + 2];
    int32_t steps = 0;
    while (steps < MAX_RING) {
        int32_t f = m->he_face[h];
        if (f != f0 && f != f1) {
            int32_t hn = m->he_next[h];
            int32_t hp = m->he_next[hn];
            int32_t vb = m->he_orig[hn];
            int32_t vc = m->he_orig[hp];
            double bx = m->vpos[vb * 3 + 0];
            double by = m->vpos[vb * 3 + 1];
            double bz = m->vpos[vb * 3 + 2];
            double ax = m->vpos[vc * 3 + 0];
            double ay = m->vpos[vc * 3 + 1];
            double az = m->vpos[vc * 3 + 2];

            double e1x = bx - cx, e1y = by - cy, e1z = bz - cz;
            double e2x = ax - cx, e2y = ay - cy, e2z = az - cz;
            double onx = e1y * e2z - e1z * e2y;
            double ony = e1z * e2x - e1x * e2z;
            double onz = e1x * e2y - e1y * e2x;

            double n1x = bx - px, n1y = by - py, n1z = bz - pz;
            double n2x = ax - px, n2y = ay - py, n2z = az - pz;
            double nnx = n1y * n2z - n1z * n2y;
            double nny = n1z * n2x - n1x * n2z;
            double nnz = n1x * n2y - n1y * n2x;

            double dot = onx * nnx + ony * nny + onz * nnz;
            double nlen2 = nnx * nnx + nny * nny + nnz * nnz;
            if (dot <= 0.0 || nlen2 <= 1.0e-20) return 0;
        }
        steps++;
        h = m->he_next[m->he_twin[h]];
        if (h == h0) break;
    }
    return 1;
}

static void build_torus_mesh(Mesh *m, int32_t trial) {
    int64_t seed = (135792468LL + (int64_t)trial * 2654435761LL) & 0x7fffffffLL;
    seed = lcg_next(seed);
    double amp1 = 0.08 + 0.12 * ((double)(seed & 1023) / 1024.0);
    seed = lcg_next(seed);
    double amp2 = 0.05 + 0.09 * ((double)(seed & 1023) / 1024.0);
    seed = lcg_next(seed);
    double phase1 = (double)(seed & 4095) * (2.0 * PI_V / 4096.0);
    seed = lcg_next(seed);
    double phase2 = (double)(seed & 4095) * (2.0 * PI_V / 4096.0);
    int32_t freq_u = 3 + (trial % 4);
    int32_t freq_v = 2 + ((trial / 2) % 3);

    for (int32_t iu = 0; iu < NU; iu++) {
        double u_ang = (double)iu * (2.0 * PI_V / (double)NU);
        double cu = fcos(u_ang);
        double su = fsin(u_ang);
        for (int32_t iv = 0; iv < NV; iv++) {
            double v_ang = (double)iv * (2.0 * PI_V / (double)NV);
            double cv = fcos(v_ang);
            double sv = fsin(v_ang);
            seed = lcg_next(seed);
            double jitter = ((double)(seed & 1023) / 1024.0 - 0.5) * 0.015;
            double r_minor = 0.72 + amp1 * fsin((double)freq_u * u_ang + phase1) * fcos((double)freq_v * v_ang) +
                             amp2 * fcos((double)(freq_u + 1) * u_ang - (double)freq_v * v_ang + phase2) +
                             jitter;
            double r_major = 2.0 + r_minor * cv;
            int32_t vid = iu * NV + iv;
            m->vpos[vid * 3 + 0] = r_major * cu;
            m->vpos[vid * 3 + 1] = r_major * su;
            m->vpos[vid * 3 + 2] = r_minor * sv;
            m->v_alive[vid] = 1;
            m->v_ver[vid] = 0;
            for (int k = 0; k < 10; k++) {
                m->vq[vid * 10 + k] = 0.0;
            }
        }
    }

    for (int32_t iu = 0; iu < NU; iu++) {
        int32_t u1 = (iu + 1 == NU) ? 0 : iu + 1;
        for (int32_t iv = 0; iv < NV; iv++) {
            int32_t v1 = (iv + 1 == NV) ? 0 : iv + 1;
            int32_t v00 = iu * NV + iv;
            int32_t v10 = u1 * NV + iv;
            int32_t v11 = u1 * NV + v1;
            int32_t v01 = iu * NV + v1;

            int32_t fa = 2 * v00;
            int32_t fb = fa + 1;
            int32_t ha = 3 * fa;
            int32_t hb = 3 * fb;

            m->f_alive[fa] = 1;
            m->f_alive[fb] = 1;

            m->he_orig[ha + 0] = v00;
            m->he_orig[ha + 1] = v10;
            m->he_orig[ha + 2] = v11;
            m->he_next[ha + 0] = ha + 1;
            m->he_next[ha + 1] = ha + 2;
            m->he_next[ha + 2] = ha + 0;
            m->he_face[ha + 0] = fa;
            m->he_face[ha + 1] = fa;
            m->he_face[ha + 2] = fa;

            m->he_orig[hb + 0] = v00;
            m->he_orig[hb + 1] = v11;
            m->he_orig[hb + 2] = v01;
            m->he_next[hb + 0] = hb + 1;
            m->he_next[hb + 1] = hb + 2;
            m->he_next[hb + 2] = hb + 0;
            m->he_face[hb + 0] = fb;
            m->he_face[hb + 1] = fb;
            m->he_face[hb + 2] = fb;

            m->v_he[v00] = ha + 0;

            m->he_twin[ha + 2] = hb + 0;
            m->he_twin[hb + 0] = ha + 2;

            int32_t iv_prev = (iv == 0) ? (NV - 1) : (iv - 1);
            int32_t fb_prev = 2 * (iu * NV + iv_prev) + 1;
            int32_t hb_prev = 3 * fb_prev;
            m->he_twin[ha + 0] = hb_prev + 1;
            m->he_twin[hb_prev + 1] = ha + 0;

            int32_t fb_right = 2 * (u1 * NV + iv) + 1;
            int32_t hb_right = 3 * fb_right;
            m->he_twin[ha + 1] = hb_right + 2;
            m->he_twin[hb_right + 2] = ha + 1;
        }
    }

    for (int32_t f = 0; f < NFACES; f++) {
        int32_t h0 = 3 * f;
        int32_t v0 = m->he_orig[h0 + 0];
        int32_t v1 = m->he_orig[h0 + 1];
        int32_t v2 = m->he_orig[h0 + 2];

        double x0 = m->vpos[v0 * 3 + 0], y0 = m->vpos[v0 * 3 + 1], z0 = m->vpos[v0 * 3 + 2];
        double x1 = m->vpos[v1 * 3 + 0], y1 = m->vpos[v1 * 3 + 1], z1 = m->vpos[v1 * 3 + 2];
        double x2 = m->vpos[v2 * 3 + 0], y2 = m->vpos[v2 * 3 + 1], z2 = m->vpos[v2 * 3 + 2];

        double e1x = x1 - x0, e1y = y1 - y0, e1z = z1 - z0;
        double e2x = x2 - x0, e2y = y2 - y0, e2z = z2 - z0;
        double nx = e1y * e2z - e1z * e2y;
        double ny = e1z * e2x - e1x * e2z;
        double nz = e1x * e2y - e1y * e2x;
        double l2 = nx * nx + ny * ny + nz * nz;
        if (l2 > 1.0e-24) {
            double inv = 1.0 / sqrt(l2);
            double a = nx * inv;
            double b = ny * inv;
            double c = nz * inv;
            double d = -(a * x0 + b * y0 + c * z0);
            double kp[10] = {
                a * a, a * b, a * c, a * d,
                b * b, b * c, b * d,
                c * c, c * d, d * d
            };
            int32_t vs[3] = {v0, v1, v2};
            for (int vi = 0; vi < 3; vi++) {
                int32_t base = vs[vi] * 10;
                for (int k = 0; k < 10; k++) {
                    m->vq[base + k] += kp[k];
                }
            }
        }
    }

    m->h_len = 0;
    m->next_eid = 0;
    for (int32_t h = 0; h < NHE; h++) {
        int32_t tw = m->he_twin[h];
        if (h < tw) {
            int32_t u = m->he_orig[h];
            int32_t v = m->he_orig[tw];
            CollapseEval ev = eval_edge_collapse(m, u, v);
            heap_push(m, h, u, v, ev);
        }
    }
}

typedef struct {
    int64_t live_verts;
    int64_t live_faces;
    int64_t collapses;
    int64_t stale_pops;
    int64_t topo_rejects;
    int64_t flip_rejects;
    int64_t topo_ok;
    double total_err;
} TrialStats;

static TrialStats run_trial(Mesh *m, int32_t trial, uint64_t *hash_io) {
    build_torus_mesh(m, trial);

    int64_t live_v = NVERTS;
    int64_t live_f = NFACES;
    int64_t collapses = 0;
    int64_t stale_pops = 0;
    int64_t topo_rejects = 0;
    int64_t flip_rejects = 0;
    double total_err = 0.0;

    while (live_f > TARGET_FACES && m->h_len > 0) {
        double cost = m->h_cost[0];
        double px = m->h_px[0];
        double py = m->h_py[0];
        double pz = m->h_pz[0];
        int32_t h0 = m->h_he[0];
        int32_t u = m->h_u[0];
        int32_t v = m->h_v[0];
        int32_t vu = m->h_vu[0];
        int32_t vv = m->h_vv[0];
        heap_pop_sift(m);

        int32_t f0 = m->he_face[h0];
        if (f0 < 0 || !m->v_alive[u] || !m->v_alive[v] || m->v_ver[u] != vu || m->v_ver[v] != vv) {
            stale_pops++;
            continue;
        }
        int32_t h1 = m->he_twin[h0];
        int32_t f1 = m->he_face[h1];
        if (f1 < 0 || f0 == f1 || m->he_orig[h0] != u || m->he_orig[h1] != v) {
            stale_pops++;
            continue;
        }

        int32_t h0_n = m->he_next[h0];
        int32_t h0_p = m->he_next[h0_n];
        int32_t h1_n = m->he_next[h1];
        int32_t h1_p = m->he_next[h1_n];
        int32_t w0 = m->he_orig[h0_p];
        int32_t w1 = m->he_orig[h1_p];

        if (w0 == w1) {
            topo_rejects++;
            continue;
        }

        int32_t du = collect_ring_neighbors(m, u, m->ring_u);
        int32_t dv = collect_ring_neighbors(m, v, m->ring_v);
        if (du < 3 || dv < 3 || du + dv - 4 > MAX_RING) {
            topo_rejects++;
            continue;
        }

        int32_t common = 0;
        for (int32_t i = 0; i < du; i++) {
            int32_t nu = m->ring_u[i];
            for (int32_t j = 0; j < dv; j++) {
                if (nu == m->ring_v[j]) {
                    common++;
                    break;
                }
            }
        }
        if (common != 2) {
            topo_rejects++;
            continue;
        }
        if (vertex_degree(m, w0) <= 3 || vertex_degree(m, w1) <= 3) {
            topo_rejects++;
            continue;
        }

        if (!check_ring_flips(m, u, f0, f1, px, py, pz) ||
            !check_ring_flips(m, v, f0, f1, px, py, pz)) {
            flip_rejects++;
            continue;
        }

        int32_t v_cnt = 0;
        int32_t vh0 = m->v_he[v];
        int32_t vh = vh0;
        while (v_cnt < MAX_RING) {
            m->v_out[v_cnt] = vh;
            v_cnt++;
            vh = m->he_next[m->he_twin[vh]];
            if (vh == vh0) break;
        }

        m->vpos[u * 3 + 0] = px;
        m->vpos[u * 3 + 1] = py;
        m->vpos[u * 3 + 2] = pz;
        for (int k = 0; k < 10; k++) {
            m->vq[u * 10 + k] += m->vq[v * 10 + k];
        }

        for (int32_t i = 0; i < v_cnt; i++) {
            m->he_orig[m->v_out[i]] = u;
        }

        int32_t t0_n = m->he_twin[h0_n];
        int32_t t0_p = m->he_twin[h0_p];
        int32_t t1_n = m->he_twin[h1_n];
        int32_t t1_p = m->he_twin[h1_p];

        m->he_twin[t0_n] = t0_p;
        m->he_twin[t0_p] = t0_n;
        m->he_twin[t1_p] = t1_n;
        m->he_twin[t1_n] = t1_p;

        m->v_he[u] = t0_p;
        m->v_he[w0] = t0_n;
        m->v_he[w1] = t1_n;

        m->v_alive[v] = 0;
        m->v_he[v] = -1;
        m->f_alive[f0] = 0;
        m->f_alive[f1] = 0;
        m->he_face[h0] = -1;
        m->he_face[h0_n] = -1;
        m->he_face[h0_p] = -1;
        m->he_face[h1] = -1;
        m->he_face[h1_n] = -1;
        m->he_face[h1_p] = -1;

        m->v_ver[u] += 1;
        m->v_ver[v] += 1;

        live_v -= 1;
        live_f -= 2;
        collapses += 1;
        total_err += cost;

        int32_t uh0 = m->v_he[u];
        int32_t uh = uh0;
        int32_t usteps = 0;
        while (usteps < MAX_RING) {
            int32_t nb = m->he_orig[m->he_twin[uh]];
            CollapseEval ev = eval_edge_collapse(m, u, nb);
            heap_push(m, uh, u, nb, ev);
            usteps++;
            uh = m->he_next[m->he_twin[uh]];
            if (uh == uh0) break;
        }
    }

    int64_t check_v = 0;
    int64_t check_f = 0;
    int64_t check_he = 0;
    int64_t ok = 1;
    uint64_t h = *hash_io;

    for (int32_t v = 0; v < NVERTS; v++) {
        if (m->v_alive[v]) {
            check_v++;
            int32_t hv = m->v_he[v];
            if (hv < 0 || m->he_face[hv] < 0 || m->he_orig[hv] != v) ok = 0;
            h = fnv64_step(h, (int64_t)v);
            h = fnv64_step(h, ri64(m->vpos[v * 3 + 0] * 100000.0));
            h = fnv64_step(h, ri64(m->vpos[v * 3 + 1] * 100000.0));
            h = fnv64_step(h, ri64(m->vpos[v * 3 + 2] * 100000.0));
        }
    }
    for (int32_t f = 0; f < NFACES; f++) {
        if (m->f_alive[f]) check_f++;
    }
    for (int32_t he = 0; he < NHE; he++) {
        if (m->he_face[he] >= 0) {
            check_he++;
            int32_t tw = m->he_twin[he];
            int32_t nx = m->he_next[he];
            int32_t nx2 = m->he_next[nx];
            int32_t nx3 = m->he_next[nx2];
            if (tw == he || m->he_twin[tw] != he || m->he_face[tw] < 0) ok = 0;
            if (nx3 != he || !m->v_alive[m->he_orig[he]]) ok = 0;
            if (m->he_orig[tw] != m->he_orig[nx]) ok = 0;
        }
    }
    if (check_v != live_v || check_f != live_f || check_he != 3 * live_f) ok = 0;
    int64_t chi = check_v - (check_he / 2) + check_f;
    if (chi != 0) ok = 0;

    h = fnv64_step(h, collapses);
    h = fnv64_step(h, stale_pops);
    h = fnv64_step(h, topo_rejects);
    h = fnv64_step(h, flip_rejects);
    h = fnv64_step(h, ri64(total_err * 1000000.0));
    *hash_io = h;

    TrialStats st;
    st.live_verts = live_v;
    st.live_faces = live_f;
    st.collapses = collapses;
    st.stale_pops = stale_pops;
    st.topo_rejects = topo_rejects;
    st.flip_rejects = flip_rejects;
    st.topo_ok = ok;
    st.total_err = total_err;
    return st;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int trials = TRIALS_PER_SCALE * scale;
    Mesh *m = (Mesh *)calloc(1, sizeof(Mesh));
    if (!m) return 1;

    int64_t sum_v = 0;
    int64_t sum_f = 0;
    int64_t sum_col = 0;
    int64_t sum_stale = 0;
    int64_t sum_topo = 0;
    int64_t sum_flip = 0;
    int64_t sum_ok = 0;
    double sum_err = 0.0;
    uint64_t fnv = 14695981039346656037ULL;

    for (int32_t t = 0; t < trials; t++) {
        TrialStats st = run_trial(m, t, &fnv);
        sum_v += st.live_verts;
        sum_f += st.live_faces;
        sum_col += st.collapses;
        sum_stale += st.stale_pops;
        sum_topo += st.topo_rejects;
        sum_flip += st.flip_rejects;
        sum_ok += st.topo_ok;
        sum_err += st.total_err;
    }

    printf("geom_qem_mesh_simplify scale=%d trials=%d init_v=%d init_f=%d target_f=%d\n",
           scale, trials, NVERTS, NFACES, TARGET_FACES);
    printf("stats rem_v=%lld rem_f=%lld collapses=%lld stale_pops=%lld topo_rej=%lld flip_rej=%lld manifold_ok=%lld/%d\n",
           (long long)sum_v, (long long)sum_f, (long long)sum_col, (long long)sum_stale,
           (long long)sum_topo, (long long)sum_flip, (long long)sum_ok, trials);
    printf("result total_qem_e6=%lld fnv64=%016llx\n",
           (long long)ri64(sum_err * 1000000.0), (unsigned long long)fnv);

    free(m);
    return 0;
}
