/*
 * 2D Bowyer-Watson Incremental Delaunay Triangulation Benchmark (C99).
 *
 * Runs 2D Bowyer-Watson incremental Delaunay triangulation on 1024 deterministic
 * points across 8 seeds using adaptive exact Shewchuk orient2d and incircle
 * predicates (pure IEEE-754 arithmetic without FMA assumptions), outputting
 * exact triangle count, perimeter_e6, and 64-bit FNV-1a hash.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_SEEDS = 8,
    N_POINTS = 1024,
    N_VERTS = N_POINTS + 3,
    MAX_TRIS = 4096,
    MAX_EDGES = 4096,
    MAX_EXP = 256
};

static const double SPLITTER = 134217729.0;
static const double CCW_ERR_BOUND = 3.3306690738754716e-16;
static const double ICC_ERR_BOUND = 1.1102230246251565e-15;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double hi;
    double lo;
} Pair;

static double abs_f64(double x) {
    return x < 0.0 ? -x : x;
}

static int64_t round_i64(double x) {
    double adj = x >= 0.0 ? (x + 0.5) : (x - 0.5);
    return (int64_t)adj;
}

static uint32_t xorshift32(uint32_t s) {
    uint32_t x = s ^ (s << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    return x;
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

/* Error-free transformations (pure IEEE-754, no FMA). */
static Pair two_sum(double a, double b) {
    double x = a + b;
    double bvirt = x - a;
    double avirt = x - bvirt;
    double bround = b - bvirt;
    double around = a - avirt;
    Pair p;
    p.hi = x;
    p.lo = around + bround;
    return p;
}

static Pair split_f64(double a) {
    double c = SPLITTER * a;
    double abig = c - a;
    double ahi = c - abig;
    double alo = a - ahi;
    Pair p;
    p.hi = ahi;
    p.lo = alo;
    return p;
}

static Pair two_product(double a, double b) {
    double x = a * b;
    Pair pa = split_f64(a);
    Pair pb = split_f64(b);
    double err1 = x - (pa.hi * pb.hi);
    double err2 = err1 - (pa.lo * pb.hi);
    double err3 = err2 - (pa.hi * pb.lo);
    Pair p;
    p.hi = x;
    p.lo = (pa.lo * pb.lo) - err3;
    return p;
}

static int fast_expansion_sum_zeroelim(int elen, const double *e, int flen, const double *f,
                                       double *h) {
    if (elen == 0) {
        for (int i = 0; i < flen; ++i) {
            h[i] = f[i];
        }
        return flen;
    }
    if (flen == 0) {
        for (int i = 0; i < elen; ++i) {
            h[i] = e[i];
        }
        return elen;
    }
    int eindex = 0;
    int findex = 0;
    double enow = e[0];
    double fnow = f[0];
    double q = 0.0;
    if ((fnow > enow) == (fnow > -enow)) {
        q = enow;
        eindex = 1;
    } else {
        q = fnow;
        findex = 1;
    }
    int hindex = 0;
    if (eindex < elen && findex < flen) {
        enow = e[eindex];
        fnow = f[findex];
        Pair p;
        if ((fnow > enow) == (fnow > -enow)) {
            p = two_sum(enow, q);
            eindex += 1;
        } else {
            p = two_sum(fnow, q);
            findex += 1;
        }
        q = p.hi;
        if (p.lo != 0.0) {
            h[hindex++] = p.lo;
        }
        while (eindex < elen && findex < flen) {
            enow = e[eindex];
            fnow = f[findex];
            if ((fnow > enow) == (fnow > -enow)) {
                p = two_sum(q, enow);
                eindex += 1;
            } else {
                p = two_sum(q, fnow);
                findex += 1;
            }
            q = p.hi;
            if (p.lo != 0.0) {
                h[hindex++] = p.lo;
            }
        }
    }
    while (eindex < elen) {
        Pair p = two_sum(q, e[eindex]);
        eindex += 1;
        q = p.hi;
        if (p.lo != 0.0) {
            h[hindex++] = p.lo;
        }
    }
    while (findex < flen) {
        Pair p = two_sum(q, f[findex]);
        findex += 1;
        q = p.hi;
        if (p.lo != 0.0) {
            h[hindex++] = p.lo;
        }
    }
    if (q != 0.0 || hindex == 0) {
        h[hindex++] = q;
    }
    return hindex;
}

static int scale_expansion_zeroelim(int elen, const double *e, double b, double *h) {
    if (elen == 0 || b == 0.0) {
        h[0] = 0.0;
        return 1;
    }
    Pair pb = split_f64(b);
    Pair p0 = two_product(e[0], b);
    int hindex = 0;
    double q = p0.hi;
    if (p0.lo != 0.0) {
        h[hindex++] = p0.lo;
    }
    for (int i = 1; i < elen; ++i) {
        double enow = e[i];
        double prod_hi = enow * b;
        Pair pa = split_f64(enow);
        double err1 = prod_hi - (pa.hi * pb.hi);
        double err2 = err1 - (pa.lo * pb.hi);
        double err3 = err2 - (pa.hi * pb.lo);
        double prod_lo = (pa.lo * pb.lo) - err3;
        Pair s1 = two_sum(q, prod_lo);
        if (s1.lo != 0.0) {
            h[hindex++] = s1.lo;
        }
        Pair s2 = two_sum(prod_hi, s1.hi);
        q = s2.hi;
        if (s2.lo != 0.0) {
            h[hindex++] = s2.lo;
        }
    }
    if (q != 0.0 || hindex == 0) {
        h[hindex++] = q;
    }
    return hindex;
}

static int two_prod_diff(double a, double b, double c, double d, double *out) {
    Pair p1 = two_product(a, b);
    Pair p2 = two_product(c, d);
    double e1[2] = {p1.lo, p1.hi};
    double e2[2] = {-p2.lo, -p2.hi};
    return fast_expansion_sum_zeroelim(2, e1, 2, e2, out);
}

static double orient2d_exact(double ax, double ay, double bx, double by, double cx, double cy) {
    double t1[8], t2[8], t3[8], s12[16], s123[24];
    int l1 = two_prod_diff(ax, by, ax, cy, t1);
    int l2 = two_prod_diff(bx, cy, bx, ay, t2);
    int l3 = two_prod_diff(cx, ay, cx, by, t3);
    int l12 = fast_expansion_sum_zeroelim(l1, t1, l2, t2, s12);
    int l123 = fast_expansion_sum_zeroelim(l12, s12, l3, t3, s123);
    return l123 > 0 ? s123[l123 - 1] : 0.0;
}

static double orient2d(double ax, double ay, double bx, double by, double cx, double cy,
                       int64_t *exact_hits) {
    double detleft = (ax - cx) * (by - cy);
    double detright = (ay - cy) * (bx - cx);
    double det = detleft - detright;
    double detsum = abs_f64(detleft) + abs_f64(detright);
    if (abs_f64(det) >= CCW_ERR_BOUND * detsum) {
        return det;
    }
    *exact_hits += 1;
    return orient2d_exact(ax, ay, bx, by, cx, cy);
}

static int scale_sq_sum(int mlen, const double *m, double x, double y, double *out) {
    double tx1[MAX_EXP], tx2[MAX_EXP], ty1[MAX_EXP], ty2[MAX_EXP];
    int lx1 = scale_expansion_zeroelim(mlen, m, x, tx1);
    int lx2 = scale_expansion_zeroelim(lx1, tx1, x, tx2);
    int ly1 = scale_expansion_zeroelim(mlen, m, y, ty1);
    int ly2 = scale_expansion_zeroelim(ly1, ty1, y, ty2);
    return fast_expansion_sum_zeroelim(lx2, tx2, ly2, ty2, out);
}

static void negate_exp(int len, double *e) {
    for (int i = 0; i < len; ++i) {
        e[i] = -e[i];
    }
}

static double incircle_exact(double ax, double ay, double bx, double by, double cx, double cy,
                             double dx, double dy) {
    double ab[8], bc[8], cd[8], da[8], ac[8], bd[8];
    int lab = two_prod_diff(ax, by, bx, ay, ab);
    int lbc = two_prod_diff(bx, cy, cx, by, bc);
    int lcd = two_prod_diff(cx, dy, dx, cy, cd);
    int lda = two_prod_diff(dx, ay, ax, dy, da);
    int lac = two_prod_diff(ax, cy, cx, ay, ac);
    int lbd = two_prod_diff(bx, dy, dx, by, bd);

    /* Minor for a: bc + cd - bd */
    double nb[8], t1[16], ma[24];
    for (int i = 0; i < lbd; ++i) {
        nb[i] = -bd[i];
    }
    int lt1 = fast_expansion_sum_zeroelim(lbc, bc, lcd, cd, t1);
    int lma = fast_expansion_sum_zeroelim(lt1, t1, lbd, nb, ma);

    /* Minor for b: -(cd + da + ac) */
    double t2[16], mb[24];
    int lt2 = fast_expansion_sum_zeroelim(lcd, cd, lda, da, t2);
    int lmb = fast_expansion_sum_zeroelim(lt2, t2, lac, ac, mb);
    negate_exp(lmb, mb);

    /* Minor for c: ab + bd + da */
    double t3[16], mc[24];
    int lt3 = fast_expansion_sum_zeroelim(lab, ab, lbd, bd, t3);
    int lmc = fast_expansion_sum_zeroelim(lt3, t3, lda, da, mc);

    /* Minor for d: -(ab + bc - ac) */
    double na[8], t4[16], md[24];
    for (int i = 0; i < lac; ++i) {
        na[i] = -ac[i];
    }
    int lt4 = fast_expansion_sum_zeroelim(lab, ab, lbc, bc, t4);
    int lmd = fast_expansion_sum_zeroelim(lt4, t4, lac, na, md);
    negate_exp(lmd, md);

    double qa[MAX_EXP], qb[MAX_EXP], qc[MAX_EXP], qd[MAX_EXP];
    int lqa = scale_sq_sum(lma, ma, ax, ay, qa);
    int lqb = scale_sq_sum(lmb, mb, bx, by, qb);
    int lqc = scale_sq_sum(lmc, mc, cx, cy, qc);
    int lqd = scale_sq_sum(lmd, md, dx, dy, qd);

    double qab[MAX_EXP], qcd[MAX_EXP], qtot[MAX_EXP];
    int lqab = fast_expansion_sum_zeroelim(lqa, qa, lqb, qb, qab);
    int lqcd = fast_expansion_sum_zeroelim(lqc, qc, lqd, qd, qcd);
    int ltot = fast_expansion_sum_zeroelim(lqab, qab, lqcd, qcd, qtot);
    return ltot > 0 ? qtot[ltot - 1] : 0.0;
}

static double incircle(double ax, double ay, double bx, double by, double cx, double cy, double dx,
                       double dy, int64_t *exact_hits) {
    double adx = ax - dx;
    double ady = ay - dy;
    double bdx = bx - dx;
    double bdy = by - dy;
    double cdx = cx - dx;
    double cdy = cy - dy;

    double bdxcdy = bdx * cdy;
    double cdxbdy = cdx * bdy;
    double alift = adx * adx + ady * ady;

    double cdxady = cdx * ady;
    double adxcdy = adx * cdy;
    double blift = bdx * bdx + bdy * bdy;

    double adxbdy = adx * bdy;
    double bdxady = bdx * ady;
    double clift = cdx * cdx + cdy * cdy;

    double det =
        alift * (bdxcdy - cdxbdy) + blift * (cdxady - adxcdy) + clift * (adxbdy - bdxady);
    double permanent = (abs_f64(bdxcdy) + abs_f64(cdxbdy)) * alift +
                       (abs_f64(cdxady) + abs_f64(adxcdy)) * blift +
                       (abs_f64(adxbdy) + abs_f64(bdxady)) * clift;
    if (abs_f64(det) >= ICC_ERR_BOUND * permanent) {
        return det;
    }
    *exact_hits += 1;
    return incircle_exact(ax, ay, bx, by, cx, cy, dx, dy);
}

static void generate_points(int seed, double *px, double *py) {
    uint32_t rng = 0x9E3779B9U ^ ((uint32_t)(seed + 1) * 0x85EBCA6BU);
    const double inv2p32 = 1.0 / 4294967296.0;
    /* 64 exact cocircular/collinear grid points (8x8) to exercise exact predicates */
    for (int k = 0; k < 64; ++k) {
        int gx = k & 7;
        int gy = k >> 3;
        px[k] = 200.0 + 80.0 * (double)gx + (double)seed;
        py[k] = 200.0 + 80.0 * (double)gy + 0.5 * (double)seed;
    }
    /* 960 deterministic pseudo-random points */
    for (int i = 64; i < N_POINTS; ++i) {
        rng = xorshift32(rng);
        double ux = (double)rng * inv2p32;
        rng = xorshift32(rng);
        double uy = (double)rng * inv2p32;
        px[i] = 10.0 + ux * 980.0;
        py[i] = 10.0 + uy * 980.0;
    }
    /* Super-triangle vertices (strictly CCW) */
    px[N_POINTS] = -10000.0;
    py[N_POINTS] = -10000.0;
    px[N_POINTS + 1] = 22000.0;
    py[N_POINTS + 1] = -10000.0;
    px[N_POINTS + 2] = 5000.0;
    py[N_POINTS + 2] = 22000.0;
}

static double dist2d(double ax, double ay, double bx, double by) {
    double dx = ax - bx;
    double dy = ay - by;
    return sqrt(dx * dx + dy * dy);
}

int main(void) {
    double px[N_VERTS];
    double py[N_VERTS];
    int t0[MAX_TRIS];
    int t1[MAX_TRIS];
    int t2[MAX_TRIS];
    int eu[MAX_EDGES];
    int ev[MAX_EDGES];

    int64_t total_tris = 0;
    int64_t exact_hits = 0;
    double total_perim = 0.0;
    uint64_t hash = FNV64_OFFSET;

    for (int seed = 0; seed < N_SEEDS; ++seed) {
        generate_points(seed, px, py);
        t0[0] = N_POINTS;
        t1[0] = N_POINTS + 1;
        t2[0] = N_POINTS + 2;
        int ntris = 1;

        for (int p = 0; p < N_POINTS; ++p) {
            double pxp = px[p];
            double pyp = py[p];
            int nedges = 0;

            for (int ti = ntris - 1; ti >= 0; --ti) {
                int a = t0[ti];
                int b = t1[ti];
                int c = t2[ti];
                double ic = incircle(px[a], py[a], px[b], py[b], px[c], py[c], pxp, pyp, &exact_hits);
                if (ic > 0.0) {
                    eu[nedges] = a;
                    ev[nedges] = b;
                    nedges += 1;
                    eu[nedges] = b;
                    ev[nedges] = c;
                    nedges += 1;
                    eu[nedges] = c;
                    ev[nedges] = a;
                    nedges += 1;
                    ntris -= 1;
                    if (ti < ntris) {
                        t0[ti] = t0[ntris];
                        t1[ti] = t1[ntris];
                        t2[ti] = t2[ntris];
                    }
                }
            }

            for (int e = 0; e < nedges; ++e) {
                int u = eu[e];
                int v = ev[e];
                int shared = 0;
                for (int j = 0; j < nedges; ++j) {
                    if (eu[j] == v && ev[j] == u) {
                        shared = 1;
                        break;
                    }
                }
                if (!shared) {
                    double ori = orient2d(px[u], py[u], px[v], py[v], pxp, pyp, &exact_hits);
                    if (ori > 0.0) {
                        t0[ntris] = u;
                        t1[ntris] = v;
                        t2[ntris] = p;
                        ntris += 1;
                    } else if (ori < 0.0) {
                        t0[ntris] = v;
                        t1[ntris] = u;
                        t2[ntris] = p;
                        ntris += 1;
                    }
                }
            }
        }

        int64_t seed_tris = 0;
        double seed_perim = 0.0;
        for (int ti = 0; ti < ntris; ++ti) {
            int a = t0[ti];
            int b = t1[ti];
            int c = t2[ti];
            if (a < N_POINTS && b < N_POINTS && c < N_POINTS) {
                seed_tris += 1;
                double p0 = dist2d(px[a], py[a], px[b], py[b]);
                double p1 = dist2d(px[b], py[b], px[c], py[c]);
                double p2 = dist2d(px[c], py[c], px[a], py[a]);
                seed_perim += p0 + p1 + p2;
                hash = fnv64_step(hash, (int64_t)a);
                hash = fnv64_step(hash, (int64_t)b);
                hash = fnv64_step(hash, (int64_t)c);
            }
        }
        total_tris += seed_tris;
        total_perim += seed_perim;
        hash = fnv64_step(hash, seed_tris);
        hash = fnv64_step(hash, round_i64(seed_perim * 1.0e6));
    }

    int64_t perim_e6 = round_i64(total_perim * 1.0e6);
    printf("delaunay_bowyer_watson seeds=%d points=%d triangles=%lld exact_hits=%lld "
           "perimeter_e6=%lld fnv64=%016llx\n",
           N_SEEDS, N_POINTS, (long long)total_tris, (long long)exact_hits, (long long)perim_e6,
           (unsigned long long)hash);
    return 0;
}
