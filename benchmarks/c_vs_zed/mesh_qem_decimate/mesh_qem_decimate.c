/*
 * Garland-Heckbert Quadric Error Metric (QEM) 3D Triangle Mesh Decimation Benchmark (C99 Reference).
 *
 * Decimates `scale * 8` deterministic bumpy closed genus-1 torus meshes (`40x24` grid: 960 vertices,
 * 1920 triangles, 2880 edges, Euler characteristic chi = V - E + F = 0) to 480 faces via binary
 * min-heap edge collapses, 2-manifold link-condition & normal-flip checks, and FNV-1a verification.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    NU = 40,
    NV = 24,
    NVERTS = NU * NV,
    NFACES = NU * NV * 2,
    NPOOL = NFACES * 3,
    TARGET_F = 480,
    TRIALS_PER_SCALE = 8,
    HCAP = 32768,
    HT_SZ = 8192,
    HT_MASK = HT_SZ - 1,
    NB_CAP = 64
};

static const double PI = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double pos[NVERTS * 3];
    double q[NVERTS * 10];
    int32_t va[NVERTS];
    int32_t vv[NVERTS];
    int32_t vh[NVERTS];
    int32_t faces[NFACES * 3];
    int32_t fa[NFACES];
    int32_t vf[NPOOL];
    int32_t vn[NPOOL];
    double hcost[HCAP];
    int64_t hkey[HCAP];
    int32_t hlen;
    int32_t nb_u[NB_CAP];
    int32_t nb_v[NB_CAP];
    int32_t ht_key[HT_SZ];
    int32_t ht_cnt[HT_SZ];
} Mesh;

typedef struct {
    double x, y, z, cost;
} CollapseOpt;

typedef struct {
    int32_t v_cnt, e_cnt, f_cnt, euler, non_manif;
    double area;
} AuditRes;

static inline double abs_f64(double x) { return x < 0.0 ? 0.0 - x : x; }

static inline int64_t quant_round(double x, double sc) {
    double s = x * sc;
    return (int64_t)(s >= 0.0 ? s + 0.5 : s - 0.5);
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    h = fnv64_byte(h, v >> 24);
    return h;
}

static inline uint64_t fnv64_q(uint64_t h, double x) {
    uint64_t u = (uint64_t)quant_round(x, 1.0e9);
    h = fnv64_u32(h, (uint32_t)(u & 0xFFFFFFFFULL));
    return fnv64_u32(h, (uint32_t)(u >> 32));
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9' || acc * 10 + (b - '0') > 1000000) return def_val;
        acc = acc * 10 + (b - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

static double sin_poly(double a) {
    double x0 = a - (double)((int64_t)(a / TWO_PI)) * TWO_PI;
    double x1 = x0 > PI ? x0 - TWO_PI : (x0 < 0.0 - PI ? x0 + TWO_PI : x0);
    double x = x1 > HALF_PI ? PI - x1 : (x1 < 0.0 - HALF_PI ? 0.0 - PI - x1 : x1);
    double x2 = x * x;
    return x * (1.0 - x2 * (1.0 / 6.0 - x2 * (1.0 / 120.0 - x2 * (1.0 / 5040.0 - x2 / 362880.0))));
}

static double eval_quadric(const double *q, double x, double y, double z) {
    double e = (q[0] * x + 2.0 * q[1] * y + 2.0 * q[2] * z + 2.0 * q[3]) * x
        + (q[4] * y + 2.0 * q[5] * z + 2.0 * q[6]) * y
        + (q[7] * z + 2.0 * q[8]) * z + q[9];
    return e < 0.0 ? 0.0 : e;
}

static CollapseOpt compute_edge_opt(const Mesh *m, int u, int v) {
    double q[10];
    int qu = u * 10, qv = v * 10;
    for (int k = 0; k < 10; k++) q[k] = m->q[qu + k] + m->q[qv + k];
    double ux = m->pos[u * 3], uy = m->pos[u * 3 + 1], uz = m->pos[u * 3 + 2];
    double vx = m->pos[v * 3], vy = m->pos[v * 3 + 1], vz = m->pos[v * 3 + 2];
    double mx = 0.5 * (ux + vx), my = 0.5 * (uy + vy), mz = 0.5 * (uz + vz);

    double c00 = q[4] * q[7] - q[5] * q[5];
    double c01 = q[2] * q[5] - q[1] * q[7];
    double c02 = q[1] * q[5] - q[2] * q[4];
    double det = q[0] * c00 + q[1] * c01 + q[2] * c02;

    if (abs_f64(det) > 1.0e-10) {
        double c11 = q[0] * q[7] - q[2] * q[2];
        double c12 = q[1] * q[2] - q[0] * q[5];
        double c22 = q[0] * q[4] - q[1] * q[1];
        double px = (0.0 - (c00 * q[3] + c01 * q[6] + c02 * q[8])) / det;
        double py = (0.0 - (c01 * q[3] + c11 * q[6] + c12 * q[8])) / det;
        double pz = (0.0 - (c02 * q[3] + c12 * q[6] + c22 * q[8])) / det;
        double dx = ux - vx, dy = uy - vy, dz = uz - vz;
        double rx = px - mx, ry = py - my, rz = pz - mz;
        if (rx * rx + ry * ry + rz * rz <= 4.0 * (dx * dx + dy * dy + dz * dz)) {
            CollapseOpt o = {px, py, pz, eval_quadric(q, px, py, pz)};
            return o;
        }
    }

    double eu = eval_quadric(q, ux, uy, uz);
    double ev = eval_quadric(q, vx, vy, vz);
    double em = eval_quadric(q, mx, my, mz);
    if (em <= eu && em <= ev) {
        CollapseOpt o = {mx, my, mz, em};
        return o;
    } else if (eu <= ev) {
        CollapseOpt o = {ux, uy, uz, eu};
        return o;
    } else {
        CollapseOpt o = {vx, vy, vz, ev};
        return o;
    }
}

static inline int64_t pack_hkey(int u, int v, int vu, int vv) {
    return ((((int64_t)u * 1024LL + (int64_t)v) * 1024LL + (int64_t)vu) * 1024LL) + (int64_t)vv;
}

static inline int heap_less(const Mesh *m, int i, int j) {
    return m->hcost[i] < m->hcost[j]
        || (m->hcost[i] == m->hcost[j] && m->hkey[i] < m->hkey[j]);
}

static void heap_push(Mesh *m, double cost, int u, int v, int vu, int vv) {
    if (m->hlen >= HCAP) return;
    int idx = m->hlen;
    m->hlen = idx + 1;
    m->hcost[idx] = cost;
    m->hkey[idx] = pack_hkey(u, v, vu, vv);
    while (idx > 0) {
        int p = (idx - 1) >> 1;
        if (heap_less(m, idx, p)) {
            double tc = m->hcost[idx];
            m->hcost[idx] = m->hcost[p];
            m->hcost[p] = tc;
            int64_t tk = m->hkey[idx];
            m->hkey[idx] = m->hkey[p];
            m->hkey[p] = tk;
            idx = p;
        } else {
            break;
        }
    }
}

static void heap_pop(Mesh *m) {
    int last = m->hlen - 1;
    m->hlen = last;
    if (last <= 0) return;
    m->hcost[0] = m->hcost[last];
    m->hkey[0] = m->hkey[last];
    int idx = 0;
    for (;;) {
        int l = idx * 2 + 1;
        if (l >= last) break;
        int r = l + 1;
        int best = (r < last && heap_less(m, r, l)) ? r : l;
        if (heap_less(m, best, idx)) {
            double tc = m->hcost[idx];
            m->hcost[idx] = m->hcost[best];
            m->hcost[best] = tc;
            int64_t tk = m->hkey[idx];
            m->hkey[idx] = m->hkey[best];
            m->hkey[best] = tk;
            idx = best;
        } else {
            break;
        }
    }
}

static void init_torus_mesh(Mesh *m, int trial) {
    int64_t s1 = lcg_next((13370001LL + (int64_t)trial * 2654435LL) & 2147483647LL);
    int64_t s2 = lcg_next(s1);
    int64_t s3 = lcg_next(s2);
    int64_t s4 = lcg_next(s3);
    double a1 = 0.08 + 0.06 * ((double)(s1 % 1000) / 1000.0);
    double a2 = 0.06 + 0.05 * ((double)(s2 % 1000) / 1000.0);
    double p1 = TWO_PI * ((double)(s3 % 1000) / 1000.0);
    double p2 = TWO_PI * ((double)(s4 % 1000) / 1000.0);

    for (int idx = 0; idx < NVERTS; idx++) {
        double u = TWO_PI * (double)(idx / NV) / (double)NU;
        double v = TWO_PI * (double)(idx % NV) / (double)NV;
        double r_minor = 0.65 + a1 * sin_poly(3.0 * u + p1 + HALF_PI) + a2 * sin_poly(2.0 * v + p2);
        double rad = 1.80 + r_minor * sin_poly(v + HALF_PI);
        m->pos[idx * 3] = rad * sin_poly(u + HALF_PI);
        m->pos[idx * 3 + 1] = rad * sin_poly(u);
        m->pos[idx * 3 + 2] = r_minor * sin_poly(v);
        m->va[idx] = 1;
        m->vv[idx] = 0;
        m->vh[idx] = -1;
        for (int k = 0; k < 10; k++) m->q[idx * 10 + k] = 0.0;
    }

    for (int fi = 0; fi < NFACES; fi++) {
        int cell = fi / 2, t = fi % 2;
        int iu = cell / NV, iv = cell % NV;
        int iu1 = (iu + 1) % NU, iv1 = (iv + 1) % NV;
        int a = iu * NV + iv;
        int b = t == 0 ? (iu1 * NV + iv) : (iu1 * NV + iv1);
        int c = t == 0 ? (iu1 * NV + iv1) : (iu * NV + iv1);
        int p0 = fi * 3;
        m->faces[p0] = a;
        m->faces[p0 + 1] = b;
        m->faces[p0 + 2] = c;
        m->fa[fi] = 1;
        m->vf[p0] = fi;
        m->vf[p0 + 1] = fi;
        m->vf[p0 + 2] = fi;
        m->vn[p0] = m->vh[a];
        m->vn[p0 + 1] = m->vh[b];
        m->vn[p0 + 2] = m->vh[c];
        m->vh[a] = p0;
        m->vh[b] = p0 + 1;
        m->vh[c] = p0 + 2;
        double ax = m->pos[a * 3], ay = m->pos[a * 3 + 1], az = m->pos[a * 3 + 2];
        double e1x = m->pos[b * 3] - ax, e1y = m->pos[b * 3 + 1] - ay, e1z = m->pos[b * 3 + 2] - az;
        double e2x = m->pos[c * 3] - ax, e2y = m->pos[c * 3 + 1] - ay, e2z = m->pos[c * 3 + 2] - az;
        double nx = e1y * e2z - e1z * e2y;
        double ny = e1z * e2x - e1x * e2z;
        double nz = e1x * e2y - e1y * e2x;
        double len = sqrt(nx * nx + ny * ny + nz * nz);
        if (len > 1.0e-12) {
            double pa = nx / len, pb = ny / len, pc = nz / len;
            double pd = 0.0 - (pa * ax + pb * ay + pc * az);
            double kp[10] = {
                pa * pa, pa * pb, pa * pc, pa * pd,
                pb * pb, pb * pc, pb * pd,
                pc * pc, pc * pd, pd * pd
            };
            int vs[3] = {a, b, c};
            for (int k = 0; k < 3; k++) {
                int qb = vs[k] * 10;
                for (int j = 0; j < 10; j++) m->q[qb + j] = m->q[qb + j] + kp[j];
            }
        }
    }

    m->hlen = 0;
    for (int ei = 0; ei < NVERTS * 3; ei++) {
        int cell = ei / 3, e = ei % 3;
        int iu = cell / NV, iv = cell % NV;
        int iu1 = (iu + 1) % NU, iv1 = (iv + 1) % NV;
        int v00 = iu * NV + iv;
        int v0 = e == 0 ? (iu1 * NV + iv) : (e == 1 ? (iu * NV + iv1) : (iu1 * NV + iv1));
        int u = v00 < v0 ? v00 : v0;
        int v = v00 < v0 ? v0 : v00;
        CollapseOpt o = compute_edge_opt(m, u, v);
        heap_push(m, o.cost, u, v, 0, 0);
    }
}

static int collect_neighbors(const Mesh *m, int v, int32_t *out, int other, int *shared_f) {
    int cnt = 0, sf = 0;
    for (int cur = m->vh[v]; cur >= 0; cur = m->vn[cur]) {
        int f = m->vf[cur];
        if (!m->fa[f]) continue;
        int a = m->faces[f * 3], b = m->faces[f * 3 + 1], c = m->faces[f * 3 + 2];
        if (a == other || b == other || c == other) sf++;
        int vs[3] = {a, b, c};
        for (int k = 0; k < 3; k++) {
            int w = vs[k];
            if (w == v) continue;
            int found = 0;
            for (int j = 0; j < cnt; j++) {
                if (out[j] == w) { found = 1; break; }
            }
            if (!found) {
                if (cnt >= NB_CAP) return -1;
                out[cnt++] = w;
            }
        }
    }
    *shared_f = sf;
    return cnt;
}

static int vertex_degree(const Mesh *m, int v) {
    int deg = 0;
    for (int cur = m->vh[v]; cur >= 0; cur = m->vn[cur]) {
        if (m->fa[m->vf[cur]]) deg++;
    }
    return deg;
}

static int check_flips(const Mesh *m, int v, int other, double px, double py, double pz) {
    for (int cur = m->vh[v]; cur >= 0; cur = m->vn[cur]) {
        int f = m->vf[cur];
        if (!m->fa[f]) continue;
        int a = m->faces[f * 3], b = m->faces[f * 3 + 1], c = m->faces[f * 3 + 2];
        if (a == other || b == other || c == other) continue;
        double ax = m->pos[a * 3], ay = m->pos[a * 3 + 1], az = m->pos[a * 3 + 2];
        double bx = m->pos[b * 3], by = m->pos[b * 3 + 1], bz = m->pos[b * 3 + 2];
        double cx = m->pos[c * 3], cy = m->pos[c * 3 + 1], cz = m->pos[c * 3 + 2];
        double onx = (by - ay) * (cz - az) - (bz - az) * (cy - ay);
        double ony = (bz - az) * (cx - ax) - (bx - ax) * (cz - az);
        double onz = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
        double ol2 = onx * onx + ony * ony + onz * onz;
        if (a == v) { ax = px; ay = py; az = pz; }
        else if (b == v) { bx = px; by = py; bz = pz; }
        else { cx = px; cy = py; cz = pz; }
        double nnx = (by - ay) * (cz - az) - (bz - az) * (cy - ay);
        double nny = (bz - az) * (cx - ax) - (bx - ax) * (cz - az);
        double nnz = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
        double nl2 = nnx * nnx + nny * nny + nnz * nnz;
        double dot = onx * nnx + ony * nny + onz * nnz;
        if (nl2 <= 1.0e-16 || dot <= 0.0 || dot * dot <= 0.04 * ol2 * nl2) return 0;
    }
    return 1;
}

static int try_collapse(Mesh *m, int u, int v, double *err_out) {
    int sf_u = 0, sf_v = 0;
    int nu = collect_neighbors(m, u, m->nb_u, v, &sf_u);
    if (nu < 0 || sf_u != 2) return 0;
    int nv = collect_neighbors(m, v, m->nb_v, u, &sf_v);
    if (nv < 0 || sf_v != 2 || nu + nv >= NB_CAP - 2) return 0;

    int common = 0, deg_ok = 1;
    for (int i = 0; i < nu; i++) {
        int wu = m->nb_u[i];
        if (wu == v) continue;
        for (int j = 0; j < nv; j++) {
            if (m->nb_v[j] == wu) {
                common++;
                if (vertex_degree(m, wu) < 4) deg_ok = 0;
                break;
            }
        }
    }
    if (common != 2 || !deg_ok) return 0;

    CollapseOpt opt = compute_edge_opt(m, u, v);
    if (!check_flips(m, u, v, opt.x, opt.y, opt.z) || !check_flips(m, v, u, opt.x, opt.y, opt.z)) {
        return 0;
    }

    m->pos[u * 3] = opt.x;
    m->pos[u * 3 + 1] = opt.y;
    m->pos[u * 3 + 2] = opt.z;
    for (int k = 0; k < 10; k++) m->q[u * 10 + k] = m->q[u * 10 + k] + m->q[v * 10 + k];
    m->va[v] = 0;
    m->vv[u] = m->vv[u] + 1;
    m->vv[v] = m->vv[v] + 1;

    int new_head = -1;
    for (int cur = m->vh[u]; cur >= 0;) {
        int nxt = m->vn[cur];
        int f = m->vf[cur];
        if (m->fa[f]) {
            int fb = f * 3;
            if (m->faces[fb] == v || m->faces[fb + 1] == v || m->faces[fb + 2] == v) {
                m->fa[f] = 0;
            } else {
                m->vn[cur] = new_head;
                new_head = cur;
            }
        }
        cur = nxt;
    }
    for (int cur = m->vh[v]; cur >= 0;) {
        int nxt = m->vn[cur];
        int f = m->vf[cur];
        if (m->fa[f]) {
            int fb = f * 3;
            if (m->faces[fb] == v) m->faces[fb] = u;
            else if (m->faces[fb + 1] == v) m->faces[fb + 1] = u;
            else if (m->faces[fb + 2] == v) m->faces[fb + 2] = u;
            m->vn[cur] = new_head;
            new_head = cur;
        }
        cur = nxt;
    }
    m->vh[u] = new_head;
    m->vh[v] = -1;

    int sf_dummy = 0;
    int deg_u = collect_neighbors(m, u, m->nb_u, -1, &sf_dummy);
    for (int i = 0; i < deg_u; i++) {
        int w = m->nb_u[i];
        int a = u < w ? u : w, b = u < w ? w : u;
        CollapseOpt eo = compute_edge_opt(m, a, b);
        heap_push(m, eo.cost, a, b, m->vv[a], m->vv[b]);
    }
    *err_out = opt.cost;
    return 1;
}

static void ht_add_edge(Mesh *m, int a, int b) {
    int u = a < b ? a : b, v = a < b ? b : a;
    int key = u * 65536 + v + 1;
    int slot = (int)(((uint32_t)key * 2654435761u) & (uint32_t)HT_MASK);
    for (;;) {
        if (m->ht_key[slot] == 0) { m->ht_key[slot] = key; m->ht_cnt[slot] = 1; return; }
        if (m->ht_key[slot] == key) { m->ht_cnt[slot] = m->ht_cnt[slot] + 1; return; }
        slot = (slot + 1) & HT_MASK;
    }
}

static AuditRes audit_mesh(Mesh *m) {
    for (int i = 0; i < HT_SZ; i++) m->ht_key[i] = 0;
    int v_cnt = 0;
    for (int i = 0; i < NVERTS; i++) { if (m->va[i]) v_cnt++; }
    int f_cnt = 0;
    double area = 0.0;
    for (int f = 0; f < NFACES; f++) {
        if (!m->fa[f]) continue;
        f_cnt++;
        int a = m->faces[f * 3], b = m->faces[f * 3 + 1], c = m->faces[f * 3 + 2];
        ht_add_edge(m, a, b);
        ht_add_edge(m, b, c);
        ht_add_edge(m, c, a);
        double ax = m->pos[a * 3], ay = m->pos[a * 3 + 1], az = m->pos[a * 3 + 2];
        double e1x = m->pos[b * 3] - ax, e1y = m->pos[b * 3 + 1] - ay, e1z = m->pos[b * 3 + 2] - az;
        double e2x = m->pos[c * 3] - ax, e2y = m->pos[c * 3 + 1] - ay, e2z = m->pos[c * 3 + 2] - az;
        double nx = e1y * e2z - e1z * e2y;
        double ny = e1z * e2x - e1x * e2z;
        double nz = e1x * e2y - e1y * e2x;
        area = area + 0.5 * sqrt(nx * nx + ny * ny + nz * nz);
    }
    int e_cnt = 0, non_manif = 0;
    for (int i = 0; i < HT_SZ; i++) {
        if (m->ht_key[i] != 0) {
            e_cnt++;
            if (m->ht_cnt[i] != 2) non_manif++;
        }
    }
    AuditRes ar = {v_cnt, e_cnt, f_cnt, v_cnt - e_cnt + f_cnt, non_manif, area};
    return ar;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n_trials = scale * TRIALS_PER_SCALE;
    Mesh *m = (Mesh *)malloc(sizeof(Mesh));
    if (!m) return 1;

    int64_t total_collapses = 0, total_rejected = 0, total_faces = 0;
    int64_t total_euler = 0, total_non_manif = 0;
    double total_qem_err = 0.0, total_area = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int t = 0; t < n_trials; t++) {
        init_torus_mesh(m, t);
        int live_f = NFACES, collapses = 0, rejected = 0;
        double qem_err = 0.0;

        while (live_f > TARGET_F && m->hlen > 0) {
            int64_t key = m->hkey[0];
            int vv = (int)(key & 1023LL);
            int vu = (int)((key >> 10) & 1023LL);
            int v = (int)((key >> 20) & 1023LL);
            int u = (int)((key >> 30) & 1023LL);
            heap_pop(m);
            if (!m->va[u] || !m->va[v] || m->vv[u] != vu || m->vv[v] != vv) continue;
            double e_cost = 0.0;
            if (try_collapse(m, u, v, &e_cost)) {
                live_f -= 2;
                collapses++;
                qem_err = qem_err + e_cost;
            } else {
                rejected++;
            }
        }

        AuditRes ar = audit_mesh(m);
        total_collapses += collapses;
        total_rejected += rejected;
        total_faces += ar.f_cnt;
        total_euler += ar.euler;
        total_non_manif += ar.non_manif;
        total_qem_err = total_qem_err + qem_err;
        total_area = total_area + ar.area;

        h = fnv64_u32(fnv64_u32(h, (uint32_t)collapses), (uint32_t)rejected);
        h = fnv64_u32(fnv64_u32(fnv64_u32(h, (uint32_t)ar.v_cnt), (uint32_t)ar.e_cnt), (uint32_t)ar.f_cnt);
        h = fnv64_u32(fnv64_u32(h, (uint32_t)ar.euler), (uint32_t)ar.non_manif);
        h = fnv64_q(fnv64_q(h, qem_err), ar.area);
        for (int i = 0; i < NVERTS; i++) {
            if (m->va[i]) {
                h = fnv64_q(fnv64_q(fnv64_q(h, m->pos[i * 3]), m->pos[i * 3 + 1]), m->pos[i * 3 + 2]);
            }
        }
    }

    printf(
        "mesh_qem_decimate scale=%d trials=%d init_v=%d init_f=%d target_f=%d\n",
        scale, n_trials, NVERTS, NFACES, TARGET_F
    );
    printf(
        "result collapses=%lld rejected=%lld final_f=%lld euler_sum=%lld non_manif=%lld "
        "qem_err_e9=%lld area_e6=%lld fnv64=%016llx\n",
        (long long)total_collapses, (long long)total_rejected, (long long)total_faces,
        (long long)total_euler, (long long)total_non_manif,
        (long long)quant_round(total_qem_err, 1.0e9), (long long)quant_round(total_area, 1.0e6),
        (unsigned long long)h
    );

    free(m);
    return 0;
}
