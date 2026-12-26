/*
 * 2D Marching Squares Contour Extraction + Chaikin Smoothing Benchmark (Strict C99).
 *
 * Deterministic workload (zero external inputs):
 *   - 256x256 multi-frequency analytic scalar field on [-3.0, 3.0]^2
 *     (4 harmonic wave octaves via polynomial sincos + 4 Gaussian extrema via polynomial exp)
 *   - 8 evenly spaced iso-levels: -1.05, -0.75, -0.45, -0.15, 0.15, 0.45, 0.75, 1.05
 *   - 16-case Marching Squares with cell-center asymptotic decider for saddle cases (5, 10)
 *   - Canonical grid-edge indexing and deterministic O(N) polyline chaining (open & closed loops)
 *   - 3 iterations of Chaikin corner-cutting smoothing per polyline
 *   - Strict non-contracting IEEE-754 f64 arithmetic (-ffp-contract=off)
 *   - Exact IEEE-754 bit-cast uint64 total length and FNV-1a length checksum output
 *
 * Bit-exact parity with Pure Zed (`render_marching_squares_iso.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_N = 256,
    CELL_N = 255,
    GRID_LEN = GRID_N * GRID_N,
    HORIZ_EDGES = GRID_N * CELL_N,
    VERT_EDGES = CELL_N * GRID_N,
    NUM_EDGES = HORIZ_EDGES + VERT_EDGES,
    NUM_LEVELS = 8,
    CHAIKIN_ITERS = 3
};

static const double DOMAIN_MIN = -3.0;
static const double CELL_H = 6.0 / 255.0;
static const double PIO2_HI = 1.57079632673412561417;
static const double PIO2_LO = 6.07710050650619224932e-11;
static const double INV_PIO2 = 0.63661977236758134308;

static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

static const double ISO_LEVELS[NUM_LEVELS] = {
    -1.05, -0.75, -0.45, -0.15, 0.15, 0.45, 0.75, 1.05
};

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static double clamp01(double x) {
    if (x < 0.0) {
        return 0.0;
    }
    if (x > 1.0) {
        return 1.0;
    }
    return x;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
               - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0
                       + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0
                       + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0
               + r * (1.0
                      + r * (0.5
                             + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1) != 0) {
            sc = sc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static void fast_sincos(double theta, double *out_cos, double *out_sin) {
    int64_t k = round_i64(theta * INV_PIO2);
    double r = theta - (double)k * PIO2_HI - (double)k * PIO2_LO;
    double r2 = r * r;
    double sr_hi = 1.0 / 362880.0
                   + r2 * (-1.0 / 39916800.0 + r2 * (1.0 / 6227020800.0));
    double sr = r * (1.0
                     + r2 * (-1.0 / 6.0
                             + r2 * (1.0 / 120.0
                                     + r2 * (-1.0 / 5040.0 + r2 * sr_hi))));
    double cr_hi = 1.0 / 40320.0
                   + r2 * (-1.0 / 3628800.0 + r2 * (1.0 / 479001600.0));
    double cr = 1.0
                + r2 * (-0.5
                        + r2 * (1.0 / 24.0
                                + r2 * (-1.0 / 720.0 + r2 * cr_hi)));
    int64_t q = k & 3;
    if (q == 0) {
        *out_cos = cr;
        *out_sin = sr;
    } else if (q == 1) {
        *out_cos = 0.0 - sr;
        *out_sin = cr;
    } else if (q == 2) {
        *out_cos = 0.0 - cr;
        *out_sin = 0.0 - sr;
    } else {
        *out_cos = sr;
        *out_sin = 0.0 - cr;
    }
}

static uint64_t f64_to_u64_bits(double x) {
    uint64_t u = 0;
    memcpy(&u, &x, sizeof(u));
    return u;
}

static uint64_t fnv64_mix_u64(uint64_t h, uint64_t v) {
    return (h ^ v) * FNV_PRIME;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    return fnv64_mix_u64(h, f64_to_u64_bits(x));
}

static double eval_field(double x, double y) {
    double c1 = 0.0, s1 = 0.0;
    double c2 = 0.0, s2 = 0.0;
    double c3 = 0.0, s3 = 0.0;
    double c4 = 0.0, s4 = 0.0;
    double c5 = 0.0, s5 = 0.0;
    double c6 = 0.0, s6 = 0.0;

    fast_sincos(1.7 * x + 0.4 * y, &c1, &s1);
    fast_sincos(1.3 * y - 0.5 * x, &c2, &s2);
    fast_sincos(3.1 * x - 2.3 * y + 0.7, &c3, &s3);
    fast_sincos(5.3 * x + 4.7 * y - 0.9, &c4, &s4);
    fast_sincos(2.9 * x - 3.7 * y, &c5, &s5);
    fast_sincos(8.9 * x + 6.1 * y, &c6, &s6);

    double dx0 = x - 0.9;
    double dy0 = y - 0.6;
    double g0 = fast_exp(-0.45 * (dx0 * dx0 + dy0 * dy0));

    double dx1 = x + 1.1;
    double dy1 = y + 0.8;
    double g1 = fast_exp(-0.50 * (dx1 * dx1 + dy1 * dy1));

    double dx2 = x + 0.7;
    double dy2 = y - 1.2;
    double g2 = fast_exp(-0.65 * (dx2 * dx2 + dy2 * dy2));

    double dx3 = x - 1.2;
    double dy3 = y + 1.0;
    double g3 = fast_exp(-0.55 * (dx3 * dx3 + dy3 * dy3));

    double w = 0.55 * s1 * c2
               + 0.35 * c3
               + 0.22 * s4 * c5
               + 0.14 * c6;
    double g = 0.60 * g0 - 0.55 * g1 + 0.40 * g2 - 0.35 * g3;
    return w + g;
}

static double edge_interp_t(double va, double vb, double iso) {
    double dv = vb - va;
    if (fabs_d(dv) > 1.0e-15) {
        return clamp01((iso - va) / dv);
    }
    return 0.5;
}

static int32_t edge_id_for_local(int32_t cx, int32_t cy, int32_t le) {
    if (le == 0) {
        return cy * CELL_N + cx;
    }
    if (le == 1) {
        return HORIZ_EDGES + cy * GRID_N + (cx + 1);
    }
    if (le == 2) {
        return (cy + 1) * CELL_N + cx;
    }
    return HORIZ_EDGES + cy * GRID_N + cx;
}

static void edge_pos_for_local(
    int32_t cx,
    int32_t cy,
    int32_t le,
    double v0,
    double v1,
    double v2,
    double v3,
    double iso,
    double *ox,
    double *oy
) {
    double x0 = DOMAIN_MIN + (double)cx * CELL_H;
    double y0 = DOMAIN_MIN + (double)cy * CELL_H;
    if (le == 0) {
        double t = edge_interp_t(v0, v1, iso);
        *ox = x0 + t * CELL_H;
        *oy = y0;
    } else if (le == 1) {
        double t = edge_interp_t(v1, v2, iso);
        *ox = x0 + CELL_H;
        *oy = y0 + t * CELL_H;
    } else if (le == 2) {
        double t = edge_interp_t(v3, v2, iso);
        *ox = x0 + t * CELL_H;
        *oy = y0 + CELL_H;
    } else {
        double t = edge_interp_t(v0, v3, iso);
        *ox = x0;
        *oy = y0 + t * CELL_H;
    }
}

typedef struct {
    int32_t *edge_adj0;
    int32_t *edge_adj1;
    int32_t *edge_deg;
    double *edge_x;
    double *edge_y;
    int32_t *touched_edges;
    int32_t touched_len;
    int32_t *seg_e0;
    int32_t *seg_e1;
    int32_t *seg_vis;
    int32_t seg_len;
    int32_t seg_cap;
    double *poly_x0;
    double *poly_y0;
    double *poly_x1;
    double *poly_y1;
    int32_t poly_cap;
} IsoWork;

static void ensure_seg_cap(IsoWork *w, int32_t need) {
    if (need <= w->seg_cap) {
        return;
    }
    int32_t ncap = w->seg_cap < 1024 ? 1024 : w->seg_cap * 2;
    while (ncap < need) {
        ncap *= 2;
    }
    w->seg_e0 = (int32_t *)realloc(w->seg_e0, (size_t)ncap * sizeof(int32_t));
    w->seg_e1 = (int32_t *)realloc(w->seg_e1, (size_t)ncap * sizeof(int32_t));
    w->seg_vis = (int32_t *)realloc(w->seg_vis, (size_t)ncap * sizeof(int32_t));
    w->seg_cap = ncap;
}

static void ensure_poly_cap(IsoWork *w, int32_t need) {
    if (need <= w->poly_cap) {
        return;
    }
    int32_t ncap = w->poly_cap < 1024 ? 1024 : w->poly_cap * 2;
    while (ncap < need) {
        ncap *= 2;
    }
    w->poly_x0 = (double *)realloc(w->poly_x0, (size_t)ncap * sizeof(double));
    w->poly_y0 = (double *)realloc(w->poly_y0, (size_t)ncap * sizeof(double));
    w->poly_x1 = (double *)realloc(w->poly_x1, (size_t)ncap * sizeof(double));
    w->poly_y1 = (double *)realloc(w->poly_y1, (size_t)ncap * sizeof(double));
    w->poly_cap = ncap;
}

static void register_edge_incident(IsoWork *w, int32_t eid, int32_t sid, double px, double py) {
    int32_t d = w->edge_deg[eid];
    if (d == 0) {
        w->edge_adj0[eid] = sid;
        w->edge_x[eid] = px;
        w->edge_y[eid] = py;
        w->edge_deg[eid] = 1;
        w->touched_edges[w->touched_len++] = eid;
    } else if (d == 1) {
        w->edge_adj1[eid] = sid;
        w->edge_deg[eid] = 2;
    }
}

static void emit_segment(
    IsoWork *w,
    int32_t cx,
    int32_t cy,
    int32_t le0,
    int32_t le1,
    double v0,
    double v1,
    double v2,
    double v3,
    double iso
) {
    int32_t e0 = edge_id_for_local(cx, cy, le0);
    int32_t e1 = edge_id_for_local(cx, cy, le1);
    double x0 = 0.0, y0 = 0.0, x1 = 0.0, y1 = 0.0;
    edge_pos_for_local(cx, cy, le0, v0, v1, v2, v3, iso, &x0, &y0);
    edge_pos_for_local(cx, cy, le1, v0, v1, v2, v3, iso, &x1, &y1);

    int32_t sid = w->seg_len;
    ensure_seg_cap(w, sid + 1);
    w->seg_e0[sid] = e0;
    w->seg_e1[sid] = e1;
    w->seg_vis[sid] = 0;
    w->seg_len = sid + 1;

    register_edge_incident(w, e0, sid, x0, y0);
    register_edge_incident(w, e1, sid, x1, y1);
}

static int32_t next_unvisited_seg(const IsoWork *w, int32_t eid) {
    int32_t s0 = w->edge_adj0[eid];
    if (s0 >= 0 && w->seg_vis[s0] == 0) {
        return s0;
    }
    int32_t s1 = w->edge_adj1[eid];
    if (s1 >= 0 && w->seg_vis[s1] == 0) {
        return s1;
    }
    return -1;
}

static int32_t trace_polyline(IsoWork *w, int32_t start_edge, int32_t first_seg, int32_t is_closed) {
    int32_t n = 0;
    ensure_poly_cap(w, 4);
    w->poly_x0[n] = w->edge_x[start_edge];
    w->poly_y0[n] = w->edge_y[start_edge];
    n = 1;

    int32_t cur_e = start_edge;
    int32_t cur_s = first_seg;
    while (cur_s >= 0) {
        w->seg_vis[cur_s] = 1;
        int32_t e0 = w->seg_e0[cur_s];
        int32_t e1 = w->seg_e1[cur_s];
        int32_t nxt_e = (e0 == cur_e) ? e1 : e0;
        if (is_closed != 0 && nxt_e == start_edge) {
            break;
        }
        ensure_poly_cap(w, n + 1);
        w->poly_x0[n] = w->edge_x[nxt_e];
        w->poly_y0[n] = w->edge_y[nxt_e];
        n += 1;
        cur_e = nxt_e;
        cur_s = next_unvisited_seg(w, cur_e);
    }
    return n;
}

static int32_t chaikin_step(IsoWork *w, int32_t n, int32_t is_closed) {
    int32_t out_n = (is_closed != 0) ? (2 * n) : (2 * (n - 1) + 2);
    ensure_poly_cap(w, out_n);
    int32_t k = 0;
    if (is_closed != 0) {
        for (int32_t i = 0; i < n; ++i) {
            int32_t j = (i + 1 < n) ? (i + 1) : 0;
            double ax = w->poly_x0[i];
            double ay = w->poly_y0[i];
            double bx = w->poly_x0[j];
            double by = w->poly_y0[j];
            w->poly_x1[k] = 0.75 * ax + 0.25 * bx;
            w->poly_y1[k] = 0.75 * ay + 0.25 * by;
            w->poly_x1[k + 1] = 0.25 * ax + 0.75 * bx;
            w->poly_y1[k + 1] = 0.25 * ay + 0.75 * by;
            k += 2;
        }
    } else {
        w->poly_x1[k] = w->poly_x0[0];
        w->poly_y1[k] = w->poly_y0[0];
        k = 1;
        for (int32_t i = 0; i + 1 < n; ++i) {
            double ax = w->poly_x0[i];
            double ay = w->poly_y0[i];
            double bx = w->poly_x0[i + 1];
            double by = w->poly_y0[i + 1];
            w->poly_x1[k] = 0.75 * ax + 0.25 * bx;
            w->poly_y1[k] = 0.75 * ay + 0.25 * by;
            w->poly_x1[k + 1] = 0.25 * ax + 0.75 * bx;
            w->poly_y1[k + 1] = 0.25 * ay + 0.75 * by;
            k += 2;
        }
        w->poly_x1[k] = w->poly_x0[n - 1];
        w->poly_y1[k] = w->poly_y0[n - 1];
        k += 1;
    }
    double *tx = w->poly_x0;
    w->poly_x0 = w->poly_x1;
    w->poly_x1 = tx;
    double *ty = w->poly_y0;
    w->poly_y0 = w->poly_y1;
    w->poly_y1 = ty;
    return k;
}

static void smooth_and_accumulate(
    IsoWork *w,
    int32_t n,
    int32_t is_closed,
    int64_t *smooth_segs,
    double *total_len,
    uint64_t *fnv
) {
    int32_t cur_n = n;
    for (int32_t it = 0; it < CHAIKIN_ITERS; ++it) {
        cur_n = chaikin_step(w, cur_n, is_closed);
    }
    int32_t seg_count = (is_closed != 0) ? cur_n : (cur_n - 1);
    *smooth_segs += (int64_t)seg_count;
    for (int32_t i = 0; i < seg_count; ++i) {
        int32_t j = (i + 1 < cur_n) ? (i + 1) : 0;
        double dx = w->poly_x0[j] - w->poly_x0[i];
        double dy = w->poly_y0[j] - w->poly_y0[i];
        double d = sqrt(dx * dx + dy * dy);
        *total_len = *total_len + d;
        *fnv = fnv64_f64(*fnv, d);
    }
}

static void reset_iso_work(IsoWork *w) {
    for (int32_t i = 0; i < w->touched_len; ++i) {
        int32_t eid = w->touched_edges[i];
        w->edge_adj0[eid] = -1;
        w->edge_adj1[eid] = -1;
        w->edge_deg[eid] = 0;
    }
    w->touched_len = 0;
    w->seg_len = 0;
}

int main(void) {
    double *field = (double *)malloc((size_t)GRID_LEN * sizeof(double));
    if (!field) {
        return 1;
    }

    for (int32_t gy = 0; gy < GRID_N; ++gy) {
        double y = DOMAIN_MIN + (double)gy * CELL_H;
        int32_t row = gy * GRID_N;
        for (int32_t gx = 0; gx < GRID_N; ++gx) {
            double x = DOMAIN_MIN + (double)gx * CELL_H;
            field[row + gx] = eval_field(x, y);
        }
    }

    IsoWork w;
    memset(&w, 0, sizeof(w));
    w.edge_adj0 = (int32_t *)malloc((size_t)NUM_EDGES * sizeof(int32_t));
    w.edge_adj1 = (int32_t *)malloc((size_t)NUM_EDGES * sizeof(int32_t));
    w.edge_deg = (int32_t *)calloc((size_t)NUM_EDGES, sizeof(int32_t));
    w.edge_x = (double *)calloc((size_t)NUM_EDGES, sizeof(double));
    w.edge_y = (double *)calloc((size_t)NUM_EDGES, sizeof(double));
    w.touched_edges = (int32_t *)malloc((size_t)NUM_EDGES * sizeof(int32_t));
    for (int32_t i = 0; i < NUM_EDGES; ++i) {
        w.edge_adj0[i] = -1;
        w.edge_adj1[i] = -1;
    }
    ensure_seg_cap(&w, 16384);
    ensure_poly_cap(&w, 8192);

    int64_t total_raw_segs = 0;
    int64_t total_polylines = 0;
    int64_t total_smooth_segs = 0;
    double total_len = 0.0;
    uint64_t fnv = FNV_OFFSET;

    for (int32_t lv = 0; lv < NUM_LEVELS; ++lv) {
        double iso = ISO_LEVELS[lv];
        reset_iso_work(&w);

        for (int32_t cy = 0; cy < CELL_N; ++cy) {
            int32_t r0 = cy * GRID_N;
            int32_t r1 = (cy + 1) * GRID_N;
            for (int32_t cx = 0; cx < CELL_N; ++cx) {
                double v0 = field[r0 + cx];
                double v1 = field[r0 + cx + 1];
                double v2 = field[r1 + cx + 1];
                double v3 = field[r1 + cx];
                int32_t mask = (v0 >= iso ? 1 : 0)
                               | (v1 >= iso ? 2 : 0)
                               | (v2 >= iso ? 4 : 0)
                               | (v3 >= iso ? 8 : 0);
                if (mask == 0 || mask == 15) {
                    continue;
                }
                if (mask == 1 || mask == 14) {
                    emit_segment(&w, cx, cy, 3, 0, v0, v1, v2, v3, iso);
                } else if (mask == 2 || mask == 13) {
                    emit_segment(&w, cx, cy, 0, 1, v0, v1, v2, v3, iso);
                } else if (mask == 3 || mask == 12) {
                    emit_segment(&w, cx, cy, 3, 1, v0, v1, v2, v3, iso);
                } else if (mask == 4 || mask == 11) {
                    emit_segment(&w, cx, cy, 1, 2, v0, v1, v2, v3, iso);
                } else if (mask == 5) {
                    double vc = 0.25 * (v0 + v1 + v2 + v3);
                    if (vc >= iso) {
                        emit_segment(&w, cx, cy, 3, 2, v0, v1, v2, v3, iso);
                        emit_segment(&w, cx, cy, 0, 1, v0, v1, v2, v3, iso);
                    } else {
                        emit_segment(&w, cx, cy, 3, 0, v0, v1, v2, v3, iso);
                        emit_segment(&w, cx, cy, 1, 2, v0, v1, v2, v3, iso);
                    }
                } else if (mask == 6 || mask == 9) {
                    emit_segment(&w, cx, cy, 0, 2, v0, v1, v2, v3, iso);
                } else if (mask == 7 || mask == 8) {
                    emit_segment(&w, cx, cy, 3, 2, v0, v1, v2, v3, iso);
                } else if (mask == 10) {
                    double vc = 0.25 * (v0 + v1 + v2 + v3);
                    if (vc >= iso) {
                        emit_segment(&w, cx, cy, 3, 0, v0, v1, v2, v3, iso);
                        emit_segment(&w, cx, cy, 1, 2, v0, v1, v2, v3, iso);
                    } else {
                        emit_segment(&w, cx, cy, 3, 2, v0, v1, v2, v3, iso);
                        emit_segment(&w, cx, cy, 0, 1, v0, v1, v2, v3, iso);
                    }
                }
            }
        }

        total_raw_segs += (int64_t)w.seg_len;

        /* Pass 1: open polylines starting from degree-1 boundary endpoints */
        for (int32_t s = 0; s < w.seg_len; ++s) {
            if (w.seg_vis[s] != 0) {
                continue;
            }
            int32_t e0 = w.seg_e0[s];
            int32_t e1 = w.seg_e1[s];
            int32_t start_e = -1;
            if (w.edge_deg[e0] == 1) {
                start_e = e0;
            } else if (w.edge_deg[e1] == 1) {
                start_e = e1;
            }
            if (start_e >= 0) {
                int32_t n = trace_polyline(&w, start_e, s, 0);
                total_polylines += 1;
                smooth_and_accumulate(&w, n, 0, &total_smooth_segs, &total_len, &fnv);
            }
        }

        /* Pass 2: closed contour loops */
        for (int32_t s = 0; s < w.seg_len; ++s) {
            if (w.seg_vis[s] != 0) {
                continue;
            }
            int32_t start_e = w.seg_e0[s];
            int32_t n = trace_polyline(&w, start_e, s, 1);
            total_polylines += 1;
            smooth_and_accumulate(&w, n, 1, &total_smooth_segs, &total_len, &fnv);
        }
    }

    uint64_t len_bits = f64_to_u64_bits(total_len);
    printf("render_marching_squares_iso grid=%dx%d levels=%d chaikin=%d "
           "raw_segs=%lld polylines=%lld smooth_segs=%lld "
           "total_len_bits=%016llx checksum=%016llx\n",
           GRID_N, GRID_N, NUM_LEVELS, CHAIKIN_ITERS,
           (long long)total_raw_segs,
           (long long)total_polylines,
           (long long)total_smooth_segs,
           (unsigned long long)len_bits,
           (unsigned long long)fnv);

    free(field);
    free(w.edge_adj0);
    free(w.edge_adj1);
    free(w.edge_deg);
    free(w.edge_x);
    free(w.edge_y);
    free(w.touched_edges);
    free(w.seg_e0);
    free(w.seg_e1);
    free(w.seg_vis);
    free(w.poly_x0);
    free(w.poly_y0);
    free(w.poly_x1);
    free(w.poly_y1);
    return 0;
}
