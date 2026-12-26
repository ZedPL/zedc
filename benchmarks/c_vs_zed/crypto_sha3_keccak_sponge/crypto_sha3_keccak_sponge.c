/*
 * FIPS 202 SHA3-256 + SHAKE256 Keccak-f[1600] Sponge Benchmark (C99)
 *
 * Deterministic workload (zero external inputs):
 *   - Startup NIST FIPS 202 Known-Answer Tests (SHA3-256 and SHAKE256 for "" and "abc")
 *   - 1 MiB (1,048,576-byte) deterministic synthetic stream (32-bit LCG)
 *   - Streaming Keccak-f[1600] sponge absorb/squeeze across 6 chunk sizes
 *     (17, 64, 136, 137, 1024, 4096 bytes) for both SHA3-256 and SHAKE256 (512-byte XOF
 *     squeezed across non-uniform chunks [13, 64, 136, 137, 162])
 *   - Chunk-invariance verification and final SHA3-256 transcript digest
 *
 * Strict C99, zero UB, -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror clean.
 * Bit-exact parity with Pure Zed (`crypto_sha3_keccak_sponge.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define STREAM_BYTES 1048576u
#define KECCAK_RATE 136u
#define XOF_BYTES 512u
#define N_CHUNKS 6u
#define N_SQUEEZE 5u
#define LCG_SEED 0x243F6A88u

static const size_t CHUNK_SIZES[N_CHUNKS] = { 17u, 64u, 136u, 137u, 1024u, 4096u };
static const size_t SQUEEZE_SIZES[N_SQUEEZE] = { 13u, 64u, 136u, 137u, 162u };

typedef struct {
    uint64_t a[25];
    uint8_t buf[KECCAK_RATE];
    size_t pos;
    size_t spos;
} KeccakSponge;

static uint64_t g_rc[24];

static uint64_t rotl64(uint64_t x, unsigned int r) {
    if (r == 0u) {
        return x;
    }
    return (x << r) | (x >> (64u - r));
}

static void init_keccak_rc(void) {
    uint32_t lfsr = 1u;
    for (unsigned int ir = 0u; ir < 24u; ir++) {
        uint64_t rc = 0u;
        for (unsigned int j = 0u; j < 7u; j++) {
            unsigned int bp = (1u << j) - 1u;
            if ((lfsr & 1u) != 0u) {
                rc |= (uint64_t)1u << bp;
            }
            uint32_t hi = (lfsr & 0x80u) != 0u ? 0x71u : 0u;
            lfsr = ((lfsr << 1u) ^ hi) & 0xffu;
        }
        g_rc[ir] = rc;
    }
}

static void keccak_f1600(uint64_t a[25]) {
    uint64_t c[5];
    uint64_t row[5];
    for (unsigned int ir = 0u; ir < 24u; ir++) {
        /* Theta */
        for (unsigned int x = 0u; x < 5u; x++) {
            c[x] = a[x] ^ a[x + 5u] ^ a[x + 10u] ^ a[x + 15u] ^ a[x + 20u];
        }
        for (unsigned int x = 0u; x < 5u; x++) {
            uint64_t d = c[(x + 4u) % 5u] ^ rotl64(c[(x + 1u) % 5u], 1u);
            for (unsigned int y = 0u; y < 5u; y++) {
                a[x + 5u * y] ^= d;
            }
        }
        /* Rho and Pi */
        uint64_t cur = a[1];
        unsigned int px = 1u;
        unsigned int py = 0u;
        for (unsigned int t = 0u; t < 24u; t++) {
            unsigned int rot = ((t + 1u) * (t + 2u) / 2u) % 64u;
            unsigned int nx = py;
            unsigned int ny = (2u * px + 3u * py) % 5u;
            unsigned int j = nx + 5u * ny;
            uint64_t tmp = a[j];
            a[j] = rotl64(cur, rot);
            cur = tmp;
            px = nx;
            py = ny;
        }
        /* Chi */
        for (unsigned int y = 0u; y < 5u; y++) {
            unsigned int base = 5u * y;
            for (unsigned int x = 0u; x < 5u; x++) {
                row[x] = a[base + x];
            }
            for (unsigned int x = 0u; x < 5u; x++) {
                a[base + x] = row[x] ^ ((~row[(x + 1u) % 5u]) & row[(x + 2u) % 5u]);
            }
        }
        /* Iota */
        a[0] ^= g_rc[ir];
    }
}

static uint64_t load_le64(const uint8_t *p) {
    return ((uint64_t)p[0])
        | ((uint64_t)p[1] << 8u)
        | ((uint64_t)p[2] << 16u)
        | ((uint64_t)p[3] << 24u)
        | ((uint64_t)p[4] << 32u)
        | ((uint64_t)p[5] << 40u)
        | ((uint64_t)p[6] << 48u)
        | ((uint64_t)p[7] << 56u);
}

static void xor_rate_block(uint64_t a[25], const uint8_t *blk) {
    for (size_t i = 0u; i < KECCAK_RATE / 8u; i++) {
        a[i] ^= load_le64(blk + i * 8u);
    }
}

static void sponge_init(KeccakSponge *sp) {
    memset(sp->a, 0, sizeof(sp->a));
    memset(sp->buf, 0, sizeof(sp->buf));
    sp->pos = 0u;
    sp->spos = 0u;
}

static void sponge_absorb(KeccakSponge *sp, const uint8_t *data, size_t len) {
    size_t off = 0u;
    if (sp->pos > 0u) {
        size_t need = KECCAK_RATE - sp->pos;
        size_t take = len < need ? len : need;
        memcpy(sp->buf + sp->pos, data, take);
        sp->pos += take;
        off += take;
        if (sp->pos == KECCAK_RATE) {
            xor_rate_block(sp->a, sp->buf);
            keccak_f1600(sp->a);
            sp->pos = 0u;
        }
    }
    while (off + KECCAK_RATE <= len) {
        xor_rate_block(sp->a, data + off);
        keccak_f1600(sp->a);
        off += KECCAK_RATE;
    }
    if (off < len) {
        size_t rem = len - off;
        memcpy(sp->buf, data + off, rem);
        sp->pos = rem;
    }
}

static void sponge_finalize(KeccakSponge *sp, uint8_t ds) {
    memset(sp->buf + sp->pos, 0, KECCAK_RATE - sp->pos);
    sp->buf[sp->pos] ^= ds;
    sp->buf[KECCAK_RATE - 1u] ^= 0x80u;
    xor_rate_block(sp->a, sp->buf);
    keccak_f1600(sp->a);
    sp->pos = 0u;
    sp->spos = 0u;
}

static void sponge_squeeze(KeccakSponge *sp, uint8_t *out, size_t len) {
    for (size_t i = 0u; i < len; i++) {
        if (sp->spos == KECCAK_RATE) {
            keccak_f1600(sp->a);
            sp->spos = 0u;
        }
        uint64_t lane = sp->a[sp->spos >> 3u];
        unsigned int shift = (unsigned int)((sp->spos & 7u) << 3u);
        out[i] = (uint8_t)((lane >> shift) & 0xffu);
        sp->spos++;
    }
}

static void sha3_256_chunked(const uint8_t *data, size_t len, size_t chunk_sz, uint8_t out[32]) {
    KeccakSponge sp;
    sponge_init(&sp);
    size_t off = 0u;
    while (off < len) {
        size_t rem = len - off;
        size_t take = rem < chunk_sz ? rem : chunk_sz;
        sponge_absorb(&sp, data + off, take);
        off += take;
    }
    sponge_finalize(&sp, 0x06u);
    sponge_squeeze(&sp, out, 32u);
}

static void shake256_chunked(const uint8_t *data, size_t len, size_t chunk_sz, uint8_t *out) {
    KeccakSponge sp;
    sponge_init(&sp);
    size_t off = 0u;
    while (off < len) {
        size_t rem = len - off;
        size_t take = rem < chunk_sz ? rem : chunk_sz;
        sponge_absorb(&sp, data + off, take);
        off += take;
    }
    sponge_finalize(&sp, 0x1fu);
    size_t out_off = 0u;
    for (size_t k = 0u; k < N_SQUEEZE; k++) {
        sponge_squeeze(&sp, out + out_off, SQUEEZE_SIZES[k]);
        out_off += SQUEEZE_SIZES[k];
    }
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') {
        return c - '0';
    }
    if (c >= 'a' && c <= 'f') {
        return c - 'a' + 10;
    }
    return 0;
}

static void parse_hex(const char *hex, uint8_t *out, size_t nbytes) {
    for (size_t i = 0u; i < nbytes; i++) {
        int hi = hex_val(hex[2u * i]);
        int lo = hex_val(hex[2u * i + 1u]);
        out[i] = (uint8_t)((hi << 4) | lo);
    }
}

static void print_hex(const uint8_t *buf, size_t nbytes) {
    static const char HEX[] = "0123456789abcdef";
    for (size_t i = 0u; i < nbytes; i++) {
        putchar(HEX[(buf[i] >> 4u) & 0x0fu]);
        putchar(HEX[buf[i] & 0x0fu]);
    }
}

static int bytes_eq(const uint8_t *a, const uint8_t *b, size_t n) {
    uint8_t diff = 0u;
    for (size_t i = 0u; i < n; i++) {
        diff |= (uint8_t)(a[i] ^ b[i]);
    }
    return diff == 0u;
}

static int run_kats(void) {
    static const uint8_t ABC[3] = { 'a', 'b', 'c' };
    uint8_t got[64];
    uint8_t exp[64];
    int passed = 0;

    /* KAT 1: SHA3-256("") */
    sha3_256_chunked(ABC, 0u, 17u, got);
    parse_hex("a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a", exp, 32u);
    if (bytes_eq(got, exp, 32u)) {
        passed++;
    }

    /* KAT 2: SHA3-256("abc") */
    sha3_256_chunked(ABC, 3u, 1u, got);
    parse_hex("3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532", exp, 32u);
    if (bytes_eq(got, exp, 32u)) {
        passed++;
    }

    /* KAT 3: SHAKE256("", 64) */
    {
        KeccakSponge sp;
        sponge_init(&sp);
        sponge_finalize(&sp, 0x1fu);
        sponge_squeeze(&sp, got, 23u);
        sponge_squeeze(&sp, got + 23u, 41u);
    }
    parse_hex(
        "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
        "d75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be",
        exp,
        64u
    );
    if (bytes_eq(got, exp, 64u)) {
        passed++;
    }

    /* KAT 4: SHAKE256("abc", 64) */
    {
        KeccakSponge sp;
        sponge_init(&sp);
        sponge_absorb(&sp, ABC, 1u);
        sponge_absorb(&sp, ABC + 1u, 2u);
        sponge_finalize(&sp, 0x1fu);
        sponge_squeeze(&sp, got, 64u);
    }
    parse_hex(
        "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
        "d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4",
        exp,
        64u
    );
    if (bytes_eq(got, exp, 64u)) {
        passed++;
    }

    return passed;
}

static void generate_stream(uint8_t *buf, size_t len) {
    uint32_t s = LCG_SEED;
    for (size_t i = 0u; i < len; i++) {
        s = (uint32_t)((uint64_t)s * 1664525u + 1013904223u);
        buf[i] = (uint8_t)((s >> 16u) & 0xffu);
    }
}

int main(void) {
    init_keccak_rc();
    int kat_pass = run_kats();

    uint8_t *stream = (uint8_t *)malloc(STREAM_BYTES);
    if (stream == NULL) {
        return 2;
    }
    generate_stream(stream, STREAM_BYTES);

    uint8_t sha3_ref[32];
    uint8_t sha3_cur[32];
    uint8_t shake_ref[XOF_BYTES];
    uint8_t shake_cur[XOF_BYTES];
    int sha3_inv = 0;
    int shake_inv = 0;

    for (size_t ci = 0u; ci < N_CHUNKS; ci++) {
        size_t cs = CHUNK_SIZES[ci];
        sha3_256_chunked(stream, STREAM_BYTES, cs, sha3_cur);
        if (ci == 0u) {
            memcpy(sha3_ref, sha3_cur, 32u);
            sha3_inv++;
        } else if (bytes_eq(sha3_ref, sha3_cur, 32u)) {
            sha3_inv++;
        }

        shake256_chunked(stream, STREAM_BYTES, cs, shake_cur);
        if (ci == 0u) {
            memcpy(shake_ref, shake_cur, XOF_BYTES);
            shake_inv++;
        } else if (bytes_eq(shake_ref, shake_cur, XOF_BYTES)) {
            shake_inv++;
        }
    }

    uint8_t tx_in[32u + XOF_BYTES];
    uint8_t tx_out[32];
    memcpy(tx_in, sha3_ref, 32u);
    memcpy(tx_in + 32u, shake_ref, XOF_BYTES);
    sha3_256_chunked(tx_in, 32u + XOF_BYTES, 136u, tx_out);

    free(stream);

    unsigned long long total_absorbed =
        (unsigned long long)STREAM_BYTES * (unsigned long long)N_CHUNKS * 2ull;
    printf(
        "crypto_sha3_keccak_sponge stream_bytes=%u chunks=%u xof_bytes=%u "
        "total_absorbed=%llu kat=%d/4 sha3_inv=%d/%u shake_inv=%d/%u\n",
        STREAM_BYTES,
        N_CHUNKS,
        XOF_BYTES,
        total_absorbed,
        kat_pass,
        sha3_inv,
        N_CHUNKS,
        shake_inv,
        N_CHUNKS
    );
    printf("sha3_256=");
    print_hex(sha3_ref, 32u);
    printf(" shake256_head32=");
    print_hex(shake_ref, 32u);
    printf(" shake256_tail32=");
    print_hex(shake_ref + (XOF_BYTES - 32u), 32u);
    printf(" transcript_sha3=");
    print_hex(tx_out, 32u);
    putchar('\n');

    return (kat_pass == 4 && sha3_inv == (int)N_CHUNKS && shake_inv == (int)N_CHUNKS) ? 0 : 1;
}
