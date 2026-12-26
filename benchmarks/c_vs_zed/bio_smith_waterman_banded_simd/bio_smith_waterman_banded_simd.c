/* Banded Affine-Gap Smith-Waterman DNA/Protein Local Alignment Benchmark
 *
 * Self-contained deterministic C99 reference for bit-exact parity against Pure-Zed.
 * Features:
 *   - Exact NCBI BLOSUM62 20x20 protein substitution matrix (gap_open=11, gap_ext=1)
 *   - DNA 4x4 transition/transversion substitution matrix (gap_open=6, gap_ext=2)
 *   - Banded Gotoh local alignment (qlen=256, half-band=31, band_width=63)
 *   - SIMD-friendly 4-lane unrolled data-parallel M/F row pass + exact E horizontal scan
 *   - Packed 4-bit traceback matrix, exact local-alignment backtracking to H==0,
 *     forward RLE CIGAR construction, independent CIGAR score/coordinate replay verification,
 *     and split-32 unsigned 64-bit FNV-1a checksum over all scores, spans, and CIGAR ops.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    SEQ_LEN = 256,
    BAND = 31,
    BW = 63,
    BW_PAD = 64,
    ALPH_PROT = 20,
    ALPH_DNA = 4,
    GAP_OPEN_PROT = 11,
    GAP_EXT_PROT = 1,
    GAP_OE_PROT = 12,
    GAP_OPEN_DNA = 6,
    GAP_EXT_DNA = 2,
    GAP_OE_DNA = 8,
    NEG_INF = -100000000,
    PAIRS_BASE = 1024,
    MAX_CIGAR = 520
};

/* Standard NCBI BLOSUM62 matrix: A R N D C Q E G H I L K M F P S T W Y V */
static const int BLOSUM62[400] = {
     4,-1,-2,-2, 0,-1,-1, 0,-2,-1,-1,-1,-1,-2,-1, 1, 0,-3,-2, 0,
    -1, 5, 0,-2,-3, 1, 0,-2, 0,-3,-2, 2,-1,-3,-2,-1,-1,-3,-2,-3,
    -2, 0, 6, 1,-3, 0, 0, 0, 1,-3,-3, 0,-2,-3,-2, 1, 0,-4,-2,-3,
    -2,-2, 1, 6,-3, 0, 2,-1,-1,-3,-4,-1,-3,-3,-1, 0,-1,-4,-3,-3,
     0,-3,-3,-3, 9,-3,-4,-3,-3,-1,-1,-3,-1,-2,-3,-1,-1,-2,-2,-1,
    -1, 1, 0, 0,-3, 5, 2,-2, 0,-3,-2, 1, 0,-3,-1, 0,-1,-2,-1,-2,
    -1, 0, 0, 2,-4, 2, 5,-2, 0,-3,-3, 1,-2,-3,-1, 0,-1,-3,-2,-2,
     0,-2, 0,-1,-3,-2,-2, 6,-2,-4,-4,-2,-3,-3,-2, 0,-2,-2,-3,-3,
    -2, 0, 1,-1,-3, 0, 0,-2, 8,-3,-3,-1,-2,-1,-2,-1,-2,-2, 2,-3,
    -1,-3,-3,-3,-1,-3,-3,-4,-3, 4, 2,-3, 1, 0,-3,-2,-1,-3,-1, 3,
    -1,-2,-3,-4,-1,-2,-3,-4,-3, 2, 4,-2, 2, 0,-3,-2,-1,-2,-1, 1,
    -1, 2, 0,-1,-3, 1, 1,-2,-1,-3,-2, 5,-1,-3,-1, 0,-1,-3,-2,-2,
    -1,-1,-2,-3,-1, 0,-2,-3,-2, 1, 2,-1, 5, 0,-2,-1,-1,-1,-1, 1,
    -2,-3,-3,-3,-2,-3,-3,-3,-1, 0, 0,-3, 0, 6,-4,-2,-2, 1, 3,-1,
    -1,-2,-2,-1,-3,-1,-1,-2,-2,-3,-3,-1,-2,-4, 7,-1,-1,-4,-3,-2,
     1,-1, 1, 0,-1, 0, 0, 0,-1,-2,-2, 0,-1,-2,-1, 4, 1,-3,-2,-2,
     0,-1, 0,-1,-1,-1,-1,-2,-2,-1,-1,-1,-1,-2,-1, 1, 5,-2,-2, 0,
    -3,-3,-4,-4,-2,-2,-3,-2,-2,-3,-2,-3,-1, 1,-4,-3,-2,11, 2,-3,
    -2,-2,-2,-3,-2,-1,-2,-3, 2,-1,-1,-2,-1, 3,-3,-2,-2, 2, 7,-1,
     0,-3,-3,-3,-1,-2,-2,-3,-3, 3, 1,-2, 1,-1,-2,-2, 0,-3,-1, 4
};

/* DNA 4x4 (A, C, G, T): match=+5, transition(A<->G, C<->T)=-3, transversion=-5 */
static const int DNA_MAT[16] = {
     5,-5,-3,-5,
    -5, 5,-5,-3,
    -3,-5, 5,-5,
    -5,-3,-5, 5
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static inline Fnv64 fnv_init(void) {
    Fnv64 h;
    h.hi = 0xcbf29ce4u;
    h.lo = 0x84222325u;
    return h;
}

static inline Fnv64 fnv_byte(Fnv64 h, uint32_t b) {
    uint32_t lo = h.lo ^ (b & 0xffu);
    uint32_t hi = h.hi;
    uint32_t lo0 = lo & 0xffffu;
    uint32_t lo1 = (lo >> 16) & 0xffffu;
    uint32_t hi0 = hi & 0xffffu;
    uint32_t hi1 = (hi >> 16) & 0xffffu;

    uint32_t c0 = lo0 * 435u;
    uint32_t c1 = lo1 * 435u + (c0 >> 16);
    uint32_t c2 = hi0 * 435u + (lo0 << 8) + (c1 >> 16);
    uint32_t c3 = hi1 * 435u + (lo1 << 8) + (c2 >> 16);

    Fnv64 out;
    out.lo = (c0 & 0xffffu) | ((c1 & 0xffffu) << 16);
    out.hi = (c2 & 0xffffu) | ((c3 & 0xffffu) << 16);
    return out;
}

static inline Fnv64 fnv_u32(Fnv64 h, uint32_t x) {
    h = fnv_byte(h, x & 0xffu);
    h = fnv_byte(h, (x >> 8) & 0xffu);
    h = fnv_byte(h, (x >> 16) & 0xffu);
    h = fnv_byte(h, (x >> 24) & 0xffu);
    return h;
}

static inline uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static inline int min_i(int a, int b) { return a < b ? a : b; }
static inline int max_i(int a, int b) { return a > b ? a : b; }

static uint32_t gen_pair(int *q, int *t, int alph, uint32_t seed) {
    uint32_t s = seed;
    for (int i = 0; i < SEQ_LEN; i++) {
        s = xorshift32(s);
        t[i] = (int)(s % (uint32_t)alph);
    }
    /* Local homologous core in [core_lo, core_hi) flanked by random sequences */
    s = xorshift32(s);
    int core_lo = 20 + (int)(s % 28u);
    s = xorshift32(s);
    int core_hi = SEQ_LEN - 20 - (int)(s % 28u);

    int tp = core_lo;
    int qi = 0;
    while (qi < SEQ_LEN) {
        s = xorshift32(s);
        if (qi < core_lo || qi >= core_hi || tp >= SEQ_LEN) {
            q[qi] = (int)(s % (uint32_t)alph);
            qi++;
        } else {
            uint32_t r = s & 255u;
            int drift = tp - qi;
            if (r < 5u && drift < BAND - 6 && tp + 3 < SEQ_LEN) {
                /* Deletion in query (skip 1..3 target residues) */
                int gl = 1 + (int)((s >> 8) % 3u);
                tp += gl;
            } else if (r < 10u && drift > -(BAND - 6) && qi + 3 < core_hi) {
                /* Insertion in query (emit 1..3 random query residues) */
                int gl = 1 + (int)((s >> 8) % 3u);
                for (int g = 0; g < gl && qi < core_hi; g++) {
                    s = xorshift32(s);
                    q[qi] = (int)(s % (uint32_t)alph);
                    qi++;
                }
            } else if (r < 56u) {
                /* Substitution */
                int alt = (int)((s >> 8) % (uint32_t)(alph - 1));
                q[qi] = (t[tp] + 1 + alt) % alph;
                qi++;
                tp++;
            } else {
                /* Conserved match */
                q[qi] = t[tp];
                qi++;
                tp++;
            }
        }
    }
    return s;
}

typedef struct {
    int best_score;
    int best_i;
    int best_j;
} AlignPeak;

static AlignPeak dp_align_sw(
    const int *q,
    const int *t,
    const int *smat,
    int alph,
    int g_oe,
    int g_ext,
    int *hp,
    int *hc,
    int *fp,
    int *fc,
    int *tb
) {
    for (int k = 0; k < BW_PAD; k++) {
        hp[k] = 0;
        fp[k] = NEG_INF;
        hc[k] = 0;
        fc[k] = NEG_INF;
    }

    int best_score = 0;
    int best_i = 0;
    int best_j = 0;

    for (int i = 1; i <= SEQ_LEN; i++) {
        int q_row = q[i - 1] * alph;
        int j_lo = max_i(1, i - BAND);
        int j_hi = min_i(SEQ_LEN, i + BAND);
        int k_lo = j_lo - i + BAND;
        int k_hi = j_hi - i + BAND;
        int row_off = i * BW;

        /* Phase A: 4-lane unrolled data-parallel M and F pass across the band */
        int k = k_lo;
        int k_end4 = k_hi - 3;
        while (k <= k_end4) {
            int j0 = k + i - BAND;
            int m0 = hp[k] + smat[q_row + t[j0 - 1]];
            int f0_o = hp[k + 1] - g_oe;
            int f0_e = fp[k + 1] - g_ext;
            int f0 = f0_e > f0_o ? f0_e : f0_o;
            int fe0 = f0_e > f0_o ? 8 : 0;
            int h0 = 0;
            int d0 = 0;
            if (m0 > 0) { h0 = m0; d0 = 1; }
            if (f0 > h0) { h0 = f0; d0 = 3; }
            fc[k] = f0;
            hc[k] = h0;
            tb[row_off + k] = d0 | fe0;

            int k1 = k + 1;
            int j1 = j0 + 1;
            int m1 = hp[k1] + smat[q_row + t[j1 - 1]];
            int f1_o = hp[k1 + 1] - g_oe;
            int f1_e = fp[k1 + 1] - g_ext;
            int f1 = f1_e > f1_o ? f1_e : f1_o;
            int fe1 = f1_e > f1_o ? 8 : 0;
            int h1 = 0;
            int d1 = 0;
            if (m1 > 0) { h1 = m1; d1 = 1; }
            if (f1 > h1) { h1 = f1; d1 = 3; }
            fc[k1] = f1;
            hc[k1] = h1;
            tb[row_off + k1] = d1 | fe1;

            int k2 = k + 2;
            int j2 = j0 + 2;
            int m2 = hp[k2] + smat[q_row + t[j2 - 1]];
            int f2_o = hp[k2 + 1] - g_oe;
            int f2_e = fp[k2 + 1] - g_ext;
            int f2 = f2_e > f2_o ? f2_e : f2_o;
            int fe2 = f2_e > f2_o ? 8 : 0;
            int h2 = 0;
            int d2 = 0;
            if (m2 > 0) { h2 = m2; d2 = 1; }
            if (f2 > h2) { h2 = f2; d2 = 3; }
            fc[k2] = f2;
            hc[k2] = h2;
            tb[row_off + k2] = d2 | fe2;

            int k3 = k + 3;
            int j3 = j0 + 3;
            int m3 = hp[k3] + smat[q_row + t[j3 - 1]];
            int f3_o = (k3 + 1 < BW) ? (hp[k3 + 1] - g_oe) : NEG_INF;
            int f3_e = (k3 + 1 < BW) ? (fp[k3 + 1] - g_ext) : NEG_INF;
            int f3 = f3_e > f3_o ? f3_e : f3_o;
            int fe3 = f3_e > f3_o ? 8 : 0;
            int h3 = 0;
            int d3 = 0;
            if (m3 > 0) { h3 = m3; d3 = 1; }
            if (f3 > h3) { h3 = f3; d3 = 3; }
            fc[k3] = f3;
            hc[k3] = h3;
            tb[row_off + k3] = d3 | fe3;

            k += 4;
        }
        while (k <= k_hi) {
            int j = k + i - BAND;
            int m = hp[k] + smat[q_row + t[j - 1]];
            int fo = (k + 1 < BW) ? (hp[k + 1] - g_oe) : NEG_INF;
            int fe = (k + 1 < BW) ? (fp[k + 1] - g_ext) : NEG_INF;
            int fv = fe > fo ? fe : fo;
            int fbit = fe > fo ? 8 : 0;
            int hv = 0;
            int dv = 0;
            if (m > 0) { hv = m; dv = 1; }
            if (fv > hv) { hv = fv; dv = 3; }
            fc[k] = fv;
            hc[k] = hv;
            tb[row_off + k] = dv | fbit;
            k++;
        }

        /* Phase B: Exact E horizontal scan + peak tracking */
        int e_cur = NEG_INF;
        int h_left = NEG_INF;
        for (int kk = k_lo; kk <= k_hi; kk++) {
            int eo = h_left - g_oe;
            int ee = e_cur - g_ext;
            int ev = ee > eo ? ee : eo;
            int ebit = ee > eo ? 4 : 0;
            int hv = hc[kk];
            int tv = tb[row_off + kk];
            if (ev > hv) {
                hv = ev;
                hc[kk] = hv;
                tv = (tv & 12) | 2;
            }
            tb[row_off + kk] = tv | ebit;
            if (hv > best_score) {
                best_score = hv;
                best_i = i;
                best_j = kk + i - BAND;
            }
            h_left = hv;
            e_cur = ev;
        }

        /* Zero out-of-band edges so next row's diagonal/up accesses stay clean */
        for (int kk = 0; kk < k_lo; kk++) {
            hc[kk] = 0;
            fc[kk] = NEG_INF;
        }
        for (int kk = k_hi + 1; kk < BW_PAD; kk++) {
            hc[kk] = 0;
            fc[kk] = NEG_INF;
        }

        int *tmp_h = hp; hp = hc; hc = tmp_h;
        int *tmp_f = fp; fp = fc; fc = tmp_f;
    }

    AlignPeak pk;
    pk.best_score = best_score;
    pk.best_i = best_i;
    pk.best_j = best_j;
    return pk;
}

typedef struct {
    int n_ops;
    int q_start;
    int t_start;
    int cm;
    int ci;
    int cd;
} TraceResult;

static TraceResult backtrack_sw(
    const int *tb,
    int best_i,
    int best_j,
    int *crev,
    int *cfwd
) {
    int i = best_i;
    int j = best_j;
    int state = 0;
    int nr = 0;
    int cm = 0;
    int ci = 0;
    int cd = 0;

    while (i > 0 && j > 0) {
        int k = j - i + BAND;
        if (k < 0 || k >= BW) {
            break;
        }
        int cell = tb[i * BW + k];
        if (state == 0) {
            int d = cell & 3;
            if (d == 0) {
                break;
            } else if (d == 1) {
                if (nr > 0 && (crev[nr - 1] & 3) == 0) {
                    crev[nr - 1] += 4;
                } else {
                    crev[nr++] = 4;
                }
                cm++;
                i--;
                j--;
            } else if (d == 2) {
                state = 1;
            } else {
                state = 2;
            }
        } else if (state == 1) {
            int ext = (cell >> 2) & 1;
            if (nr > 0 && (crev[nr - 1] & 3) == 2) {
                crev[nr - 1] += 4;
            } else {
                crev[nr++] = 6;
            }
            cd++;
            j--;
            state = ext == 1 ? 1 : 0;
        } else {
            int ext = (cell >> 3) & 1;
            if (nr > 0 && (crev[nr - 1] & 3) == 1) {
                crev[nr - 1] += 4;
            } else {
                crev[nr++] = 5;
            }
            ci++;
            i--;
            state = ext == 1 ? 2 : 0;
        }
    }

    for (int p = 0; p < nr; p++) {
        cfwd[p] = crev[nr - 1 - p];
    }

    TraceResult tr;
    tr.n_ops = nr;
    tr.q_start = i;
    tr.t_start = j;
    tr.cm = cm;
    tr.ci = ci;
    tr.cd = cd;
    return tr;
}

static int verify_cigar_sw(
    const int *q,
    const int *t,
    const int *smat,
    int alph,
    int g_open,
    int g_ext,
    int q_start,
    int t_start,
    int best_i,
    int best_j,
    const int *cfwd,
    int n_ops,
    int expected_score
) {
    int qi = q_start;
    int tj = t_start;
    int sc = 0;
    for (int p = 0; p < n_ops; p++) {
        int op = cfwd[p] & 3;
        int ln = cfwd[p] >> 2;
        if (op == 0) {
            for (int r = 0; r < ln; r++) {
                sc += smat[q[qi] * alph + t[tj]];
                qi++;
                tj++;
            }
        } else if (op == 1) {
            sc -= g_open + g_ext * ln;
            qi += ln;
        } else {
            sc -= g_open + g_ext * ln;
            tj += ln;
        }
    }
    return (qi == best_i && tj == best_j && sc == expected_score) ? 1 : 0;
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int n_pairs = PAIRS_BASE * scale;

    int q[SEQ_LEN];
    int t[SEQ_LEN];
    int hp[BW_PAD];
    int hc[BW_PAD];
    int fp[BW_PAD];
    int fc[BW_PAD];
    int crev[MAX_CIGAR];
    int cfwd[MAX_CIGAR];
    int *tb = (int *)calloc((size_t)(SEQ_LEN + 1) * (size_t)BW, sizeof(int));
    if (!tb) return 1;

    uint32_t seed = 2654435769u;
    Fnv64 h = fnv_init();
    int64_t total_score = 0;
    int64_t prot_score = 0;
    int64_t dna_score = 0;
    int64_t total_ops = 0;
    int64_t total_m = 0;
    int64_t total_i = 0;
    int64_t total_d = 0;
    int64_t verified = 0;

    for (int pid = 0; pid < n_pairs; pid++) {
        int is_dna = ((pid & 3) == 3) ? 1 : 0;
        const int *smat = is_dna ? DNA_MAT : BLOSUM62;
        int alph = is_dna ? ALPH_DNA : ALPH_PROT;
        int g_open = is_dna ? GAP_OPEN_DNA : GAP_OPEN_PROT;
        int g_ext = is_dna ? GAP_EXT_DNA : GAP_EXT_PROT;
        int g_oe = is_dna ? GAP_OE_DNA : GAP_OE_PROT;

        seed = gen_pair(q, t, alph, seed);
        AlignPeak pk = dp_align_sw(q, t, smat, alph, g_oe, g_ext, hp, hc, fp, fc, tb);
        TraceResult tr = backtrack_sw(tb, pk.best_i, pk.best_j, crev, cfwd);
        int ok = verify_cigar_sw(
            q, t, smat, alph, g_open, g_ext,
            tr.q_start, tr.t_start, pk.best_i, pk.best_j,
            cfwd, tr.n_ops, pk.best_score
        );

        total_score += pk.best_score;
        if (is_dna) {
            dna_score += pk.best_score;
        } else {
            prot_score += pk.best_score;
        }
        total_ops += tr.n_ops;
        total_m += tr.cm;
        total_i += tr.ci;
        total_d += tr.cd;
        verified += ok;

        h = fnv_u32(h, (uint32_t)pid);
        h = fnv_u32(h, (uint32_t)pk.best_score);
        h = fnv_u32(h, (uint32_t)tr.q_start);
        h = fnv_u32(h, (uint32_t)tr.t_start);
        h = fnv_u32(h, (uint32_t)pk.best_i);
        h = fnv_u32(h, (uint32_t)pk.best_j);
        h = fnv_u32(h, (uint32_t)tr.n_ops);
        for (int p = 0; p < tr.n_ops; p++) {
            h = fnv_u32(h, (uint32_t)cfwd[p]);
        }
    }

    printf(
        "bio_smith_waterman_banded_simd scale=%d pairs=%d qlen=%d band=%d\n",
        scale, n_pairs, SEQ_LEN, BAND
    );
    printf(
        "result total_score=%lld prot_score=%lld dna_score=%lld "
        "cigar_ops=%lld cigar_m=%lld cigar_i=%lld cigar_d=%lld "
        "verified=%lld/%d fnv64=%08x%08x\n",
        (long long)total_score, (long long)prot_score, (long long)dna_score,
        (long long)total_ops, (long long)total_m, (long long)total_i,
        (long long)total_d, (long long)verified, n_pairs, h.hi, h.lo
    );

    free(tb);
    return (verified == n_pairs) ? 0 : 1;
}
