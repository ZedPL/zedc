/*
 * Knuth Algorithm X / Dancing Links (DLX) Exact-Cover Sudoku & N-Queens Solver (C99 Reference).
 *
 * Implements a flat-array doubly-linked toroidal matrix (L, R, U, D, C, S) with MRV column
 * selection and iterative backtracking. Solves N * 8 deterministic hard 9x9 Sudoku instances
 * (with group automorphisms) paired with N * 8 10-Queens exact-cover instances (1x: N=1, 8x: N=8),
 * reporting total solutions, DLX search nodes, and 64-bit FNV-1a digest.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_NODES 4096
#define MAX_DEPTH 128

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const char *const SUDOKU_PUZZLES[8] = {
    /* 0: AI Escargot */
    "100007090030020008009600500005300900010080002600004000300000010040000007007000300",
    /* 1: Arto Inkala 2012 */
    "800000000003600000070090200050007000000045700000100030001000068008500010090000400",
    /* 2: Golden Nugget */
    "000000039000001005003050800008090006070002000100400000009080050020000600400700000",
    /* 3: Platinum Blonde */
    "000000012000000003002300400001800005060070800000009000008500000900040500470006000",
    /* 4: Easter Monster */
    "100000002090400050006000700050903000000070000000850040700000600030009080002000001",
    /* 5: Hard 17-clue #1 */
    "000000010400000000020000000000050407008000300001090000300400200050100000000806000",
    /* 6: Top95 #1 */
    "400000805030000000000700000020000060000080400000010000000603070500200000104000000",
    /* 7: Tareq's Hard */
    "000000000000003085001020000000507000004000100090000000500000073002010000000040009"
};

typedef struct {
    int l[MAX_NODES];
    int r[MAX_NODES];
    int u[MAX_NODES];
    int d[MAX_NODES];
    int c[MAX_NODES];
    int s[MAX_NODES];
    int row_id[MAX_NODES];
    int st_col[MAX_DEPTH];
    int st_row[MAX_DEPTH];
    int n_nodes;
} Dlx;

typedef struct {
    int64_t sols;
    int64_t nodes;
    uint64_t digest;
} SolveStats;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v & 0xFFu);
    h = fnv64_byte(h, (v >> 8) & 0xFFu);
    h = fnv64_byte(h, (v >> 16) & 0xFFu);
    h = fnv64_byte(h, (v >> 24) & 0xFFu);
    return h;
}

static void dlx_init(Dlx *dlx, int n_primary, int n_total) {
    dlx->l[0] = n_primary;
    dlx->r[0] = (n_primary > 0) ? 1 : 0;
    dlx->u[0] = 0;
    dlx->d[0] = 0;
    dlx->c[0] = 0;
    dlx->s[0] = 0;
    dlx->row_id[0] = -1;

    for (int i = 1; i <= n_primary; i++) {
        dlx->l[i] = i - 1;
        dlx->r[i] = (i == n_primary) ? 0 : (i + 1);
        dlx->u[i] = i;
        dlx->d[i] = i;
        dlx->c[i] = i;
        dlx->s[i] = 0;
        dlx->row_id[i] = -1;
    }
    for (int i = n_primary + 1; i <= n_total; i++) {
        dlx->l[i] = i;
        dlx->r[i] = i;
        dlx->u[i] = i;
        dlx->d[i] = i;
        dlx->c[i] = i;
        dlx->s[i] = 0;
        dlx->row_id[i] = -1;
    }
    dlx->n_nodes = n_total + 1;
}

static void dlx_add_row4(Dlx *dlx, int rid, int c0, int c1, int c2, int c3) {
    int cols[4] = {c0, c1, c2, c3};
    int base = dlx->n_nodes;
    for (int k = 0; k < 4; k++) {
        int idx = base + k;
        int col = cols[k];
        int up = dlx->u[col];
        dlx->l[idx] = base + ((k + 3) & 3);
        dlx->r[idx] = base + ((k + 1) & 3);
        dlx->u[idx] = up;
        dlx->d[idx] = col;
        dlx->d[up] = idx;
        dlx->u[col] = idx;
        dlx->c[idx] = col;
        dlx->s[col]++;
        dlx->row_id[idx] = rid;
    }
    dlx->n_nodes = base + 4;
}

static inline void dlx_cover(Dlx *dlx, int col) {
    dlx->r[dlx->l[col]] = dlx->r[col];
    dlx->l[dlx->r[col]] = dlx->l[col];
    for (int i = dlx->d[col]; i != col; i = dlx->d[i]) {
        for (int j = dlx->r[i]; j != i; j = dlx->r[j]) {
            dlx->u[dlx->d[j]] = dlx->u[j];
            dlx->d[dlx->u[j]] = dlx->d[j];
            dlx->s[dlx->c[j]]--;
        }
    }
}

static inline void dlx_uncover(Dlx *dlx, int col) {
    for (int i = dlx->u[col]; i != col; i = dlx->u[i]) {
        for (int j = dlx->l[i]; j != i; j = dlx->l[j]) {
            dlx->s[dlx->c[j]]++;
            dlx->d[dlx->u[j]] = j;
            dlx->u[dlx->d[j]] = j;
        }
    }
    dlx->l[dlx->r[col]] = col;
    dlx->r[dlx->l[col]] = col;
}

static SolveStats dlx_solve(Dlx *dlx, uint64_t digest) {
    int64_t sols = 0;
    int64_t nodes = 0;
    int depth = 0;
    int entering = 1;

    while (depth >= 0) {
        if (entering) {
            int first = dlx->r[0];
            if (first == 0) {
                sols++;
                uint32_t acc = (uint32_t)depth;
                for (int k = 0; k < depth; k++) {
                    acc = acc * 16777619u ^ (uint32_t)dlx->row_id[dlx->st_row[k]];
                }
                digest = fnv64_u32(digest, acc);
                depth--;
                entering = 0;
            } else {
                int best_c = first;
                int best_s = dlx->s[first];
                for (int j = dlx->r[first]; j != 0 && best_s > 1; j = dlx->r[j]) {
                    int sj = dlx->s[j];
                    if (sj < best_s) {
                        best_s = sj;
                        best_c = j;
                    }
                }
                if (best_s == 0) {
                    depth--;
                    entering = 0;
                } else {
                    nodes++;
                    dlx_cover(dlx, best_c);
                    dlx->st_col[depth] = best_c;
                    int r = dlx->d[best_c];
                    dlx->st_row[depth] = r;
                    for (int j = dlx->r[r]; j != r; j = dlx->r[j]) {
                        dlx_cover(dlx, dlx->c[j]);
                    }
                    depth++;
                    entering = 1;
                }
            }
        } else {
            int col = dlx->st_col[depth];
            int r = dlx->st_row[depth];
            for (int j = dlx->l[r]; j != r; j = dlx->l[j]) {
                dlx_uncover(dlx, dlx->c[j]);
            }
            r = dlx->d[r];
            if (r != col) {
                dlx->st_row[depth] = r;
                for (int j = dlx->r[r]; j != r; j = dlx->r[j]) {
                    dlx_cover(dlx, dlx->c[j]);
                }
                depth++;
                entering = 1;
            } else {
                dlx_uncover(dlx, col);
                depth--;
                entering = 0;
            }
        }
    }

    SolveStats st;
    st.sols = sols;
    st.nodes = nodes;
    st.digest = digest;
    return st;
}

static void build_sudoku(Dlx *dlx, int inst_id) {
    int p_idx = inst_id % 8;
    int round = inst_id / 8;
    int shift = (round * 3) % 9;
    int transpose = round & 1;
    int band_shift = round % 3;
    const char *puz = SUDOKU_PUZZLES[p_idx];

    dlx_init(dlx, 324, 324);
    for (int r = 0; r < 9; r++) {
        for (int c = 0; c < 9; c++) {
            int sr = transpose ? c : r;
            int sc = transpose ? r : c;
            int band = ((sr / 3) + band_shift) % 3;
            int tr = band * 3 + (sr % 3);
            int tc = sc;
            int raw = puz[r * 9 + c] - '0';
            int clue = (raw > 0) ? (((raw - 1 + shift) % 9) + 1) : 0;
            int box = (tr / 3) * 3 + (tc / 3);
            int d_lo = (clue > 0) ? (clue - 1) : 0;
            int d_hi = (clue > 0) ? clue : 9;
            for (int d = d_lo; d < d_hi; d++) {
                int rid = (tr * 9 + tc) * 9 + d;
                int c0 = 1 + tr * 9 + tc;
                int c1 = 82 + tr * 9 + d;
                int c2 = 163 + tc * 9 + d;
                int c3 = 244 + box * 9 + d;
                dlx_add_row4(dlx, rid, c0, c1, c2, c3);
            }
        }
    }
}

static void build_nqueens10(Dlx *dlx, int inst_id) {
    int q = 10;
    int n_primary = 2 * q;
    int n_total = 2 * q + 2 * (2 * q - 1);
    dlx_init(dlx, n_primary, n_total);
    for (int ri = 0; ri < q; ri++) {
        int r = (ri + inst_id) % q;
        for (int ci = 0; ci < q; ci++) {
            int c = (ci + inst_id * 3) % q;
            int rid = r * q + c;
            int c0 = 1 + r;
            int c1 = 1 + q + c;
            int c2 = 1 + 2 * q + (r - c + (q - 1));
            int c3 = 1 + 2 * q + (2 * q - 1) + (r + c);
            dlx_add_row4(dlx, rid, c0, c1, c2, c3);
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char ch = s[i];
        if (ch < '0' || ch > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(ch - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int count = scale * 8;

    Dlx *dlx = (Dlx *)malloc(sizeof(Dlx));
    if (!dlx) {
        return 1;
    }

    int64_t sudoku_sols = 0;
    int64_t sudoku_nodes = 0;
    int64_t queens_sols = 0;
    int64_t queens_nodes = 0;
    uint64_t digest = FNV64_OFFSET;

    for (int k = 0; k < count; k++) {
        build_sudoku(dlx, k);
        SolveStats s_st = dlx_solve(dlx, digest);
        sudoku_sols += s_st.sols;
        sudoku_nodes += s_st.nodes;
        digest = s_st.digest;

        build_nqueens10(dlx, k);
        SolveStats q_st = dlx_solve(dlx, digest);
        queens_sols += q_st.sols;
        queens_nodes += q_st.nodes;
        digest = q_st.digest;
    }

    free(dlx);

    int64_t total_sols = sudoku_sols + queens_sols;
    int64_t total_nodes = sudoku_nodes + queens_nodes;
    printf("dancing_links scale=%d instances=%d\n", scale, count);
    printf("result solutions=%lld sudoku_sols=%lld queens_sols=%lld nodes=%lld fnv64=%016llx\n",
           (long long)total_sols,
           (long long)sudoku_sols,
           (long long)queens_sols,
           (long long)total_nodes,
           (unsigned long long)digest);
    return 0;
}
