# AES-256-CTR + GHASH (AES-GCM) C99 vs. Pure-Zed Benchmark (`b_aes_gcm`)

## Algorithm Description

Both `aes_gcm.c` (C99) and `aes_gcm.zed` (100% pure Zed, `PortCaps = []`) implement full
table-free, constant-time-friendly **AES-256-GCM** (NIST SP 800-38D) from scratch with zero
lookup tables and zero external crypto dependencies:

- **Table-Free AES S-Box (`GF(2^8)`)**: Computes `xtime(a)` modulo `x^8 + x^4 + x^3 + x + 1`
  (`0x11b`) branchlessly, constant-time 8-step `gf256_mul(a, b)`, multiplicative inverse
  `x^254` via an 11-multiplication addition chain (`0^254 = 0`), and the AES affine transform
  `inv ^ rotl8(inv, 1) ^ rotl8(inv, 2) ^ rotl8(inv, 3) ^ rotl8(inv, 4) ^ 0x63`.
- **AES-256 Key Schedule**: Expands a 256-bit (32-byte) key into 60 big-endian 32-bit round-key
  words (15 round keys for 14 rounds) using `SubWord`, `RotWord`, and dynamic `xtime` `Rcon`.
- **AES-256 Block Cipher**: 14 rounds of `SubBytes`, `ShiftRows`, branchless `MixColumns`
  (rounds 1..13), and `AddRoundKey` operating on 4 × 32-bit column words with zero heap
  allocations per block.
- **CTR Stream Encryption (96-bit IV)**: Forms `J0 = IV || 0x00000001`, computes
  `E_K(J0)` for final tag masking, and encrypts/decrypts plaintext blocks starting from
  counter `2` (`inc_32(J0)`), supporting arbitrary non-block-aligned lengths.
- **Constant-Time `GF(2^128)` GHASH**: Computes hash subkey `H = AES_K(0^128)` and performs
  branchless bit-serial multiplication modulo `x^128 + x^7 + x^2 + x + 1` (reflected
  `R = 0xE1000000 << 96`) over four 32-bit words, authenticating zero-padded AAD,
  zero-padded ciphertext, and the 128-bit length block `be64(aad_bits) || be64(msg_bits)`.
- **64-bit FNV-1a Checksum**: Computes unsigned 64-bit FNV-1a (`offset = 0xcbf29ce484222325`,
  `prime = 0x00000100000001b3`) over `ciphertext || tag` (implemented via overflow-free 32-bit
  limbs in pure Zed for exact `uint64_t` bit parity with C99).

## Input Parameters (`1x` and `8x` Scales)

Both binaries accept a single positive integer CLI argument `argv[1]`:
- Values `1..64` act as scale multipliers of `32768` bytes (`1` -> `32768`, `8` -> `262144`).
- Values `> 64` specify `buf_bytes` directly (`32768` for `1x`, `262144` for `8x`).
- Default (no argument): `32768` bytes (`1x`).

Each run executes:
1. **NIST SP 800-38D AES-256-GCM Test Case 16** (256-bit key, 96-bit IV, 20-byte AAD,
   60-byte plaintext) — encrypt, verify exact ciphertext & 128-bit tag, decrypt & verify
   plaintext and tag roundtrip.
2. **Deterministic Buffer Encrypt + Decrypt Roundtrip**:
   - LCG stream (`seed = 0x243f6a88`, `st = (st * 1664525 + 1013904223) & 0xFFFFFFFF`,
     `byte = (st >> 16) & 0xFF`) generates a 32-byte key, 12-byte IV, 32-byte AAD, and
     `buf_bytes` plaintext (`1x`: `32768` bytes / 32 KiB; `8x`: `262144` bytes / 256 KiB).
   - Encrypts and authenticates `(ct, tag)`, decrypts and re-authenticates `(dec, dtag)`,
     checks `dec == pt && dtag == tag`, and hashes `ct || tag` with 64-bit FNV-1a.

## Build Commands

```bash
# C99 reference
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/systems/aes_gcm.c -o /tmp/aes_gcm_c

# Pure-Zed (stage2_o3 emit-obj + rt_shim.c + CLI entry shim)
/working_dir/s2_b_aes_gcm emit-obj \
    benchmarks/c_vs_zed/systems/aes_gcm.zed /tmp/aes_gcm_zed.o
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c \
    zed/selfhost/stage1_driver/rt_shim.c -o /tmp/rt_shim.o
gcc -no-pie /tmp/s1_cli_entry.o /tmp/rt_shim.o /tmp/aes_gcm_zed.o \
    -o /tmp/aes_gcm_zed -lm
```

## Checksum & SHA-256 Parity Log

All outputs were verified under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (0 RC leaks,
0 traps) and independently cross-checked against OpenSSL / Python `cryptography` `AESGCM`:

| Scale | `buf_bytes` | NIST TC16 | Roundtrip | 128-bit GCM Tag (hex) | 64-bit FNV-1a (`ct \|\| tag`) | Stdout SHA-256 (C99 == Pure-Zed) |
| :--- | ---: | :--- | :--- | :--- | :--- | :--- |
| `1x` | `32768` | `PASS` | `PASS` | `8b9452850015da20c7e58ad47dadcf7a` | `4bb9e5f51c819c3a` | `83229605216c87fed0f9d9928d1e0d492ac5f89fabec0f3143b542251f35e9e7` |
| `8x` | `262144` | `PASS` | `PASS` | `4f5f138f079480e115296f1ce14ec33c` | `99f58553fa4ae85c` | `e27f39d862ecacae6441e5f1d488ff2fde7ddb14e403ab7013c3c29aae86cc2a` |

### Wall-Clock Scaling (3-Run Median)

| Implementation | `1x` (32 KiB) | `8x` (256 KiB) | `8x / 1x` Ratio |
| :--- | ---: | ---: | ---: |
| C99 (`gcc -O3 -march=native`) | `166.57 ms` | `1327.32 ms` | `7.97x` |
| Pure-Zed (`stage2_o3`, strict RC) | `634.24 ms` | `5062.24 ms` | `7.98x` |
