/* 3D Median-Split KD-Tree Construction & Priority-Bounded k=8 Nearest-Neighbor Queries.
 *
 * - Deterministic 3D point cloud (1x: 1,024 pts / 256 queries; 8x: 8,192 pts / 2,048 queries)
 * - Balanced median-split 3D KD-Tree via iterative quickselect (median-of-3, strict total order)
 * - Iterative priority-bounded k=8 nearest-neighbor search with max-heap pruning
 * - Bit-exact neighbor ID sum, squared-distance checksum, and 64-bit FNV-1a digest
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_PTS = 1024,
    BASE_QUERIES = 256,
    K_NN = 8,
    STACK_CAP = 64
};

static const uint64_t FNV64_OFFSET = UINT64_C(0xcbf29ce484222325);
static const uint64_t FNV64_PRIME = UINT64_C(0x100000001b3);
static const double INF_D2 = 1.0e30;
static const int INF_ID = 2147483647;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline double lcg_unit(int64_t s) {
    return (double)((s >> 6) & 65535LL) / 65536.0;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static inline int64_t round_i64(double x) {
    double adj = (x >= 0.0) ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

typedef struct {
    int n_pts;
    double *px, *py, *pz;
    int *pt_id;
    double *nx, *ny, *nz;
    int *axis;
    int *left, *right;
} KdTree;

static int kd_alloc(KdTree *kd, int n_pts) {
    kd->n_pts = n_pts;
    kd->px = (double *)malloc((size_t)n_pts * sizeof(double));
    kd->py = (double *)malloc((size_t)n_pts * sizeof(double));
    kd->pz = (double *)malloc((size_t)n_pts * sizeof(double));
    kd->pt_id = (int *)malloc((size_t)n_pts * sizeof(int));
    kd->nx = (double *)malloc((size_t)n_pts * sizeof(double));
    kd->ny = (double *)malloc((size_t)n_pts * sizeof(double));
    kd->nz = (double *)malloc((size_t)n_pts * sizeof(double));
    kd->axis = (int *)malloc((size_t)n_pts * sizeof(int));
    kd->left = (int *)malloc((size_t)n_pts * sizeof(int));
    kd->right = (int *)malloc((size_t)n_pts * sizeof(int));
    return kd->px && kd->py && kd->pz && kd->pt_id && kd->nx && kd->ny && kd->nz && kd->axis &&
           kd->left && kd->right;
}

static void kd_free(KdTree *kd) {
    free(kd->px);
    free(kd->py);
    free(kd->pz);
    free(kd->pt_id);
    free(kd->nx);
    free(kd->ny);
    free(kd->nz);
    free(kd->axis);
    free(kd->left);
    free(kd->right);
}

static void init_points(KdTree *kd) {
    int64_t s = 135792468LL;
    for (int i = 0; i < kd->n_pts; i++) {
        s = lcg_next(s);
        kd->px[i] = (lcg_unit(s) * 2.0 - 1.0) * 100.0;
        s = lcg_next(s);
        kd->py[i] = (lcg_unit(s) * 2.0 - 1.0) * 100.0;
        s = lcg_next(s);
        kd->pz[i] = (lcg_unit(s) * 2.0 - 1.0) * 100.0;
    }
}

static inline double pt_coord(const KdTree *kd, int ax, int p) {
    return (ax == 0) ? kd->px[p] : ((ax == 1) ? kd->py[p] : kd->pz[p]);
}

static inline int less_pt(const KdTree *kd, int ax, int a, int b) {
    double ca = pt_coord(kd, ax, a);
    double cb = pt_coord(kd, ax, b);
    return (ca < cb) || (ca == cb && a < b);
}

static int median3_idx(const KdTree *kd, int ax, const int *idx, int lo, int mid, int hi) {
    int a = idx[lo], b = idx[mid], c = idx[hi];
    if (less_pt(kd, ax, a, b)) {
        if (less_pt(kd, ax, b, c)) return mid;
        return less_pt(kd, ax, a, c) ? hi : lo;
    }
    if (less_pt(kd, ax, a, c)) return lo;
    return less_pt(kd, ax, b, c) ? hi : mid;
}

static void quickselect(const KdTree *kd, int *idx, int ax, int lo, int hi, int target) {
    while (lo < hi) {
        int mid = lo + (hi - lo) / 2;
        int piv_i = median3_idx(kd, ax, idx, lo, mid, hi);
        int piv = idx[piv_i];
        idx[piv_i] = idx[hi];
        idx[hi] = piv;

        int store = lo;
        for (int i = lo; i < hi; i++) {
            if (less_pt(kd, ax, idx[i], piv)) {
                int tmp = idx[store];
                idx[store] = idx[i];
                idx[i] = tmp;
                store++;
            }
        }
        idx[hi] = idx[store];
        idx[store] = piv;

        if (store == target) return;
        if (target < store) {
            hi = store - 1;
        } else {
            lo = store + 1;
        }
    }
}

static int build_kdtree(KdTree *kd) {
    int *idx = (int *)malloc((size_t)kd->n_pts * sizeof(int));
    if (!idx) return 0;
    for (int i = 0; i < kd->n_pts; i++) idx[i] = i;

    int stk_nid[STACK_CAP];
    int stk_lo[STACK_CAP];
    int stk_hi[STACK_CAP];
    int stk_dep[STACK_CAP];
    int sp = 0;
    int next_nid = 1;

    stk_nid[sp] = 0;
    stk_lo[sp] = 0;
    stk_hi[sp] = kd->n_pts - 1;
    stk_dep[sp] = 0;
    sp++;

    while (sp > 0) {
        sp--;
        int nid = stk_nid[sp];
        int lo = stk_lo[sp];
        int hi = stk_hi[sp];
        int dep = stk_dep[sp];
        int ax = dep % 3;
        int mid = lo + (hi - lo) / 2;

        if (lo < hi) {
            quickselect(kd, idx, ax, lo, hi, mid);
        }
        int p = idx[mid];
        kd->pt_id[nid] = p;
        kd->nx[nid] = kd->px[p];
        kd->ny[nid] = kd->py[p];
        kd->nz[nid] = kd->pz[p];
        kd->axis[nid] = ax;

        if (lo <= mid - 1) {
            int lid = next_nid++;
            kd->left[nid] = lid;
            stk_nid[sp] = lid;
            stk_lo[sp] = lo;
            stk_hi[sp] = mid - 1;
            stk_dep[sp] = dep + 1;
            sp++;
        } else {
            kd->left[nid] = -1;
        }

        if (mid + 1 <= hi) {
            int rid = next_nid++;
            kd->right[nid] = rid;
            stk_nid[sp] = rid;
            stk_lo[sp] = mid + 1;
            stk_hi[sp] = hi;
            stk_dep[sp] = dep + 1;
            sp++;
        } else {
            kd->right[nid] = -1;
        }
    }

    free(idx);
    return next_nid;
}

static inline int worse_cand(double d2_a, int id_a, double d2_b, int id_b) {
    return (d2_a > d2_b) || (d2_a == d2_b && id_a > id_b);
}

static void heap_replace_root(double *hd2, int *hid, double d2, int pid) {
    int pos = 0;
    while (pos * 2 + 1 < K_NN) {
        int lc = pos * 2 + 1;
        int rc = lc + 1;
        int best = lc;
        if (rc < K_NN && worse_cand(hd2[rc], hid[rc], hd2[lc], hid[lc])) {
            best = rc;
        }
        if (worse_cand(hd2[best], hid[best], d2, pid)) {
            hd2[pos] = hd2[best];
            hid[pos] = hid[best];
            pos = best;
        } else {
            break;
        }
    }
    hd2[pos] = d2;
    hid[pos] = pid;
}

static void sort_top_k(double *hd2, int *hid) {
    for (int i = 1; i < K_NN; i++) {
        double kd2 = hd2[i];
        int kid = hid[i];
        int j = i - 1;
        while (j >= 0 && worse_cand(hd2[j], hid[j], kd2, kid)) {
            hd2[j + 1] = hd2[j];
            hid[j + 1] = hid[j];
            j--;
        }
        hd2[j + 1] = kd2;
        hid[j + 1] = kid;
    }
}

static void query_knn(
    const KdTree *kd,
    double qx, double qy, double qz,
    double *hd2, int *hid,
    int *stk_node, double *stk_lb,
    int64_t *id_sum, double *d2_sum, uint64_t *h_out
) {
    for (int k = 0; k < K_NN; k++) {
        hd2[k] = INF_D2;
        hid[k] = INF_ID;
    }

    int sp = 0;
    stk_node[sp] = 0;
    stk_lb[sp] = 0.0;
    sp++;

    while (sp > 0) {
        sp--;
        int nid = stk_node[sp];
        double lb = stk_lb[sp];
        if (lb > hd2[0]) {
            continue;
        }

        double x = kd->nx[nid];
        double y = kd->ny[nid];
        double z = kd->nz[nid];
        double dx = qx - x;
        double dy = qy - y;
        double dz = qz - z;
        double d2 = dx * dx + dy * dy + dz * dz;
        int pid = kd->pt_id[nid];
        if (worse_cand(hd2[0], hid[0], d2, pid)) {
            heap_replace_root(hd2, hid, d2, pid);
        }

        int ax = kd->axis[nid];
        double diff = (ax == 0) ? dx : ((ax == 1) ? dy : dz);
        int near_c = (diff < 0.0) ? kd->left[nid] : kd->right[nid];
        int far_c = (diff < 0.0) ? kd->right[nid] : kd->left[nid];
        double plane_d2 = diff * diff;

        if (far_c >= 0 && plane_d2 <= hd2[0]) {
            stk_node[sp] = far_c;
            stk_lb[sp] = plane_d2;
            sp++;
        }
        if (near_c >= 0) {
            stk_node[sp] = near_c;
            stk_lb[sp] = 0.0;
            sp++;
        }
    }

    sort_top_k(hd2, hid);
    uint64_t h = *h_out;
    for (int k = 0; k < K_NN; k++) {
        *id_sum += (int64_t)hid[k];
        *d2_sum += hd2[k];
        h = fnv64_step(h, (int64_t)hid[k]);
        h = fnv64_step(h, round_i64(hd2[k] * 1.0e6));
    }
    *h_out = h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_pts = BASE_PTS * scale;
    int n_queries = BASE_QUERIES * scale;

    KdTree kd;
    if (!kd_alloc(&kd, n_pts)) return 1;
    init_points(&kd);
    int node_count = build_kdtree(&kd);

    double hd2[K_NN];
    int hid[K_NN];
    int stk_node[STACK_CAP];
    double stk_lb[STACK_CAP];

    int64_t s = 987654321LL;
    int64_t id_sum = 0;
    double d2_sum = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int q = 0; q < n_queries; q++) {
        s = lcg_next(s);
        double qx = (lcg_unit(s) * 2.0 - 1.0) * 100.0;
        s = lcg_next(s);
        double qy = (lcg_unit(s) * 2.0 - 1.0) * 100.0;
        s = lcg_next(s);
        double qz = (lcg_unit(s) * 2.0 - 1.0) * 100.0;
        query_knn(&kd, qx, qy, qz, hd2, hid, stk_node, stk_lb, &id_sum, &d2_sum, &h);
    }

    int64_t d2_e6 = round_i64(d2_sum * 1.0e6);
    printf("bench=kd_tree scale=%d n_pts=%d nodes=%d queries=%d k=%d\n",
           scale, n_pts, node_count, n_queries, K_NN);
    printf("result id_sum=%lld d2_chk_e6=%lld fnv64=%016llx\n",
           (long long)id_sum, (long long)d2_e6, (unsigned long long)h);

    kd_free(&kd);
    return 0;
}
