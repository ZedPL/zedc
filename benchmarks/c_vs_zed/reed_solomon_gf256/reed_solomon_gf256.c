/*
 * GF(2^8) Reed-Solomon RS(255, 223) FEC Encoder + Berlekamp-Massey / Chien / Forney Decoder.
 * Primitive polynomial: 0x11d (x^8 + x^4 + x^3 + x^2 + 1), t = 16 (32 parity symbols).
 * Accepts optional integer scale arg argv[1] (default 1; 128 codewords per scale unit).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GF_POLY 0x11d
#define RS_N 255
#define RS_K 223
#define RS_NSYM 32
#define RS_T 16
#define BLOCKS_PER_SCALE 128
#define LCG_MASK 2147483647ULL
#define FNV64_OFFSET 0xcbf29ce484222325ULL
#define FNV64_PRIME 0x00000100000001b3ULL

typedef struct {
    int exp[512];
    int log[256];
    int gen[RS_NSYM + 1];
} RsTables;

static uint64_t lcg_next(uint64_t s) {
    return (s * 1103515245ULL + 12345ULL) & LCG_MASK;
}

static uint64_t fnv_byte(uint64_t h, int b) {
    return (h ^ (uint64_t)(b & 255)) * FNV64_PRIME;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (int)(c - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static int gf_mul(const RsTables *t, int a, int b) {
    if (a == 0 || b == 0) {
        return 0;
    }
    return t->exp[t->log[a] + t->log[b]];
}

static int gf_div(const RsTables *t, int a, int b) {
    if (a == 0) {
        return 0;
    }
    return t->exp[t->log[a] + 255 - t->log[b]];
}

static void init_tables(RsTables *t) {
    memset(t->log, 0, sizeof(t->log));
    int x = 1;
    for (int i = 0; i < 255; i++) {
        t->exp[i] = x;
        t->log[x] = i;
        x <<= 1;
        if ((x & 256) != 0) {
            x ^= GF_POLY;
        }
    }
    for (int i = 255; i < 512; i++) {
        t->exp[i] = t->exp[i - 255];
    }

    /* Generator polynomial g(x) = prod_{j=0..31} (x + alpha^j), high-degree first. */
    int g[RS_NSYM + 1];
    memset(g, 0, sizeof(g));
    g[0] = 1;
    for (int j = 0; j < RS_NSYM; j++) {
        int root = t->exp[j];
        int next[RS_NSYM + 1];
        memset(next, 0, sizeof(next));
        for (int k = 0; k <= j; k++) {
            next[k] ^= g[k];
            next[k + 1] ^= gf_mul(t, g[k], root);
        }
        memcpy(g, next, sizeof(g));
    }
    memcpy(t->gen, g, sizeof(g));
}

static void rs_encode(const RsTables *t, const int msg[RS_K], int cw[RS_N]) {
    int rem[RS_NSYM];
    memset(rem, 0, sizeof(rem));
    for (int i = 0; i < RS_K; i++) {
        int m = msg[i];
        cw[i] = m;
        int fb = m ^ rem[0];
        for (int j = 0; j < RS_NSYM - 1; j++) {
            rem[j] = rem[j + 1] ^ gf_mul(t, fb, t->gen[j + 1]);
        }
        rem[RS_NSYM - 1] = gf_mul(t, fb, t->gen[RS_NSYM]);
    }
    for (int j = 0; j < RS_NSYM; j++) {
        cw[RS_K + j] = rem[j];
    }
}

static int rs_syndromes(const RsTables *t, const int cw[RS_N], int syn[RS_NSYM]) {
    int any = 0;
    for (int j = 0; j < RS_NSYM; j++) {
        int root = t->exp[j];
        int acc = 0;
        for (int i = 0; i < RS_N; i++) {
            acc = gf_mul(t, acc, root) ^ cw[i];
        }
        syn[j] = acc;
        if (acc != 0) {
            any = 1;
        }
    }
    return any;
}

static int rs_berlekamp_massey(const RsTables *t, const int syn[RS_NSYM], int lam[RS_NSYM + 1]) {
    int b_poly[RS_NSYM + 1];
    memset(lam, 0, (size_t)(RS_NSYM + 1) * sizeof(int));
    memset(b_poly, 0, sizeof(b_poly));
    lam[0] = 1;
    b_poly[0] = 1;
    int l_deg = 0;
    int m = 1;
    int b_val = 1;

    for (int n = 0; n < RS_NSYM; n++) {
        int d = syn[n];
        for (int i = 1; i <= l_deg; i++) {
            d ^= gf_mul(t, lam[i], syn[n - i]);
        }
        if (d == 0) {
            m++;
        } else {
            int tmp[RS_NSYM + 1];
            memcpy(tmp, lam, sizeof(tmp));
            int coef = gf_div(t, d, b_val);
            for (int i = 0; i <= RS_NSYM - m; i++) {
                lam[i + m] ^= gf_mul(t, coef, b_poly[i]);
            }
            if (2 * l_deg <= n) {
                l_deg = n + 1 - l_deg;
                memcpy(b_poly, tmp, sizeof(b_poly));
                b_val = d;
                m = 1;
            } else {
                m++;
            }
        }
    }
    return l_deg;
}

static int rs_chien_search(
    const RsTables *t,
    const int lam[RS_NSYM + 1],
    int l_deg,
    int err_pos[RS_T],
    int err_q[RS_T]
) {
    int reg[RS_T + 1];
    for (int i = 0; i <= l_deg; i++) {
        reg[i] = lam[i];
    }
    int found = 0;
    for (int q = 0; q < RS_N; q++) {
        int sum = 0;
        for (int i = 0; i <= l_deg; i++) {
            sum ^= reg[i];
        }
        if (sum == 0 && found < RS_T) {
            int p = (q == 0) ? 0 : (RS_N - q);
            err_pos[found] = (RS_N - 1) - p;
            err_q[found] = q;
            found++;
        }
        for (int i = 1; i <= l_deg; i++) {
            reg[i] = gf_mul(t, reg[i], t->exp[i]);
        }
    }
    return found;
}

static void rs_forney_correct(
    const RsTables *t,
    const int syn[RS_NSYM],
    const int lam[RS_NSYM + 1],
    int l_deg,
    const int err_pos[RS_T],
    const int err_q[RS_T],
    int n_found,
    int cw[RS_N]
) {
    int omega[RS_NSYM];
    for (int i = 0; i < RS_NSYM; i++) {
        int acc = 0;
        int lim = (i < l_deg) ? i : l_deg;
        for (int j = 0; j <= lim; j++) {
            acc ^= gf_mul(t, lam[j], syn[i - j]);
        }
        omega[i] = acc;
    }

    for (int k = 0; k < n_found; k++) {
        int q = err_q[k];
        int x_inv = t->exp[q];
        int x_val = t->exp[(q == 0) ? 0 : (RS_N - q)];

        int num = 0;
        int x_pow = 1;
        for (int i = 0; i < RS_NSYM; i++) {
            num ^= gf_mul(t, omega[i], x_pow);
            x_pow = gf_mul(t, x_pow, x_inv);
        }

        int x_inv2 = gf_mul(t, x_inv, x_inv);
        int den = 0;
        int p2 = 1;
        for (int i = 1; i <= l_deg; i += 2) {
            den ^= gf_mul(t, lam[i], p2);
            p2 = gf_mul(t, p2, x_inv2);
        }

        if (den != 0) {
            int mag = gf_mul(t, x_val, gf_div(t, num, den));
            cw[err_pos[k]] ^= mag;
        }
    }
}

static int rs_decode(const RsTables *t, int cw[RS_N]) {
    int syn[RS_NSYM];
    if (!rs_syndromes(t, cw, syn)) {
        return 0;
    }
    int lam[RS_NSYM + 1];
    int l_deg = rs_berlekamp_massey(t, syn, lam);
    if (l_deg <= 0 || l_deg > RS_T) {
        return -1;
    }
    int err_pos[RS_T];
    int err_q[RS_T];
    int n_found = rs_chien_search(t, lam, l_deg, err_pos, err_q);
    if (n_found != l_deg) {
        return -1;
    }
    rs_forney_correct(t, syn, lam, l_deg, err_pos, err_q, n_found, cw);
    return n_found;
}

static void u32_hex(uint32_t v, char out[9]) {
    static const char HEX[] = "0123456789abcdef";
    for (int k = 0; k < 8; k++) {
        out[k] = HEX[(v >> ((7 - k) * 4)) & 15U];
    }
    out[8] = '\0';
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_blocks = scale * BLOCKS_PER_SCALE;

    RsTables tab;
    init_tables(&tab);

    int tot_injected = 0;
    int tot_corrected = 0;
    int tot_zero = 0;
    int tot_lossless = 0;
    int tot_mismatches = 0;
    uint64_t fnv = FNV64_OFFSET;

    int msg[RS_K];
    int enc[RS_N];
    int rx[RS_N];
    int used[RS_N];

    for (int blk = 0; blk < total_blocks; blk++) {
        uint64_t seed = (135792468ULL + (uint64_t)blk * 2654435761ULL) & LCG_MASK;
        for (int i = 0; i < RS_K; i++) {
            seed = lcg_next(seed);
            msg[i] = (int)((seed >> 8) & 255ULL);
        }

        rs_encode(&tab, msg, enc);
        memcpy(rx, enc, sizeof(rx));
        memset(used, 0, sizeof(used));

        int n_err = blk % (RS_T + 1);
        for (int e = 0; e < n_err; e++) {
            seed = lcg_next(seed);
            int pos = (int)((seed >> 4) % (uint64_t)RS_N);
            while (used[pos] != 0) {
                pos = (pos + 1) % RS_N;
            }
            used[pos] = 1;
            seed = lcg_next(seed);
            int mag = (int)((seed >> 8) % 255ULL) + 1;
            rx[pos] ^= mag;
        }
        tot_injected += n_err;

        int corrected = rs_decode(&tab, rx);
        if (corrected == 0) {
            tot_zero++;
        } else if (corrected > 0) {
            tot_corrected += corrected;
        }

        int bad = 0;
        for (int i = 0; i < RS_N; i++) {
            if (rx[i] != enc[i]) {
                bad++;
            }
        }
        if (bad == 0) {
            tot_lossless++;
        }
        tot_mismatches += bad;

        for (int i = 0; i < RS_K; i++) {
            fnv = fnv_byte(fnv, rx[i]);
        }
    }

    char hi_hex[9];
    char lo_hex[9];
    u32_hex((uint32_t)(fnv >> 32), hi_hex);
    u32_hex((uint32_t)(fnv & 0xffffffffULL), lo_hex);

    printf(
        "reed_solomon_gf256 scale=%d blocks=%d n=%d k=%d t=%d poly=0x11d\n"
        "fec injected_errors=%d corrected_errors=%d zero_err_blocks=%d\n"
        "verify lossless_blocks=%d/%d byte_mismatches=%d fnv64=%s%s\n",
        scale,
        total_blocks,
        RS_N,
        RS_K,
        RS_T,
        tot_injected,
        tot_corrected,
        tot_zero,
        tot_lossless,
        total_blocks,
        tot_mismatches,
        hi_hex,
        lo_hex
    );
    return 0;
}
