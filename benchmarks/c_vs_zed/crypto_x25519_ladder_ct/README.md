# Constant-Time RFC 7748 X25519 Montgomery Ladder (`crypto_x25519_ladder_ct`)

Deterministic constant-time Curve25519 (X25519) Montgomery ladder scalar multiplication benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic pure Zed (`PortCaps = []`, `stage2_o3` native AOT) with 100% bit-exact deterministic output parity and strict Perceus zero-leak verification.

## Workload Architecture

Zero-external-input workload parameterized by integer CLI `scale` (default `1`) implementing RFC 7748 X25519 over $GF(2^{255} - 19)$:

- **5x51-Bit Limb Field Arithmetic (`Fe { l0, l1, l2, l3, l4 }`)**:
  - Overflow-free 10x25.5-bit split multiplication (`fe_mul`), symmetric squaring (`fe_sq`), and $a_{24} = 121665$ scaling (`fe_mul_a24`) in pure 64-bit integer arithmetic with full alternating 26/25-bit carry propagation back to radix-$2^{51}$ limbs.
  - Constant-time biased subtraction (`fe_sub` with $2p$ bias), branchless XOR-mask conditional swap (`fe_cswap`), constant-time Fermat inversion $z^{2^{255}-21}$ via standard 254-squaring + 11-multiplication addition chain (`fe_inv`), and branchless canonical reduction modulo $p = 2^{255} - 19$ (`fe_canonical`).
  - RFC 7748 §5 scalar clamping (`k[0] &= 248`, `k[31] &= 127`, `k[31] |= 64`), bit-255 input masking (`u[31] &= 127`), and 255-step constant-time Montgomery ladder.
- **Phase 1 — RFC 7748 Official Test Vectors (`kat_pass = 5/5`)**:
  - Verifies Section 5.2 Test Vector 1, Section 5.2 Test Vector 2, Section 5.2 1-iteration basepoint (`X25519(9, 9)`), Section 6.1 Alice & Bob public key generation, and Section 6.1 Diffie-Hellman shared-secret agreement (`4a5d9d5b...1742`).
- **Phase 2 — Iterated Montgomery Ladder (`100 * scale` sequential steps)**:
  - Runs `100 * scale` dependent sequential steps starting from `k = u = 9` (`next_k = x25519(k, u)`, `next_u = k`), folding every 32-byte intermediate into a split-32 64-bit FNV-1a digest and reporting the final 8-byte hex prefix (`iter_head`). At `scale=10` (1,000 iterations), `iter_head` matches RFC 7748 §5.2's official 1,000-iteration test vector (`684cf59ba8330955...`).
- **Phase 3 — Deterministic Diffie-Hellman Batch (`16 * scale` pairs)**:
  - Generates `16 * scale` deterministic Alice/Bob keypairs via LCG (`seed0 = 0x25519c99`), executes full 4-multiplication DH handshakes, verifies constant-time shared-secret equality and non-zero output (`ct_eq32` & `ct_nonzero32`), and folds each shared secret into `fnv64`.

## Input Sizes & Exact Expected Output

| Scale | Total X25519 Muls | RFC 7748 KATs | Iterated Steps | Final `iter_head` | DH Pairs | Expected `fnv64` |
| :--- | ---: | :---: | ---: | :--- | :---: | :--- |
| `1x` (default) | 171 | `5/5` | 100 | `b1a5a73158904c02` | `16/16` | `e0c706811a07f175` |
| `8x` | 1,319 | `5/5` | 800 | `2de9b4d2664411c7` | `128/128` | `e8eae1a261a23569` |
| `10x` (RFC 1k) | 1,647 | `5/5` | 1,000 | `684cf59ba8330955` | `160/160` | `917e1070cefa9cec` |

Exact stdout lines:

```text
crypto_x25519_ladder_ct scale=1 total_muls=171 kat_pass=5/5 iter_steps=100 iter_head=b1a5a73158904c02 dh_ok=16/16 fnv64=e0c706811a07f175
crypto_x25519_ladder_ct scale=8 total_muls=1319 kat_pass=5/5 iter_steps=800 iter_head=2de9b4d2664411c7 dh_ok=128/128 fnv64=e8eae1a261a23569
crypto_x25519_ladder_ct scale=10 total_muls=1647 kat_pass=5/5 iter_steps=1000 iter_head=684cf59ba8330955 dh_ok=160/160 fnv64=917e1070cefa9cec
```

## Measured Performance (7-Run Median)

| Scale | C99 (`gcc -O3 -ffp-contract=off -lm`) | Pure Zed (`stage2_o3` AOT) | Zed / C99 Ratio |
| :--- | ---: | ---: | ---: |
| `1x` | 15.00 ms | 21.27 ms | 1.42x |
| `8x` | 110.32 ms | 154.07 ms | 1.40x |

## Build & Verify

```bash
# Strict C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/crypto_x25519_ladder_ct/crypto_x25519_ladder_ct.c \
    -o /tmp/x25519_c -lm

# Pure Zed (format, check, emit-obj, link)
zedc fmt --check benchmarks/c_vs_zed/crypto_x25519_ladder_ct/crypto_x25519_ladder_ct.zed
zedc check benchmarks/c_vs_zed/crypto_x25519_ladder_ct/crypto_x25519_ladder_ct.zed
zedc emit-obj benchmarks/c_vs_zed/crypto_x25519_ladder_ct/crypto_x25519_ladder_ct.zed /tmp/x25519_zed.o
gcc -O2 /tmp/x25519_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/x25519_zed

# Bit-exact parity & strict Perceus zero-leak verification
diff -u <(/tmp/x25519_c 1) <(/tmp/x25519_zed 1)
diff -u <(/tmp/x25519_c 8) <(/tmp/x25519_zed 8)
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/x25519_zed 1
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/x25519_zed 8
```
