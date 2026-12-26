# Zstandard-Style FSE (tANS) Entropy Coder Benchmark (`comp_zstd_fse_compress`)

Deterministic, bit-exact C99 (`-O3 -ffp-contract=off -march=native`) vs. pure-Zed (`PortCaps = []`) benchmark implementing a Zstandard-style Finite State Entropy (FSE / tANS) coder over 64 KiB structured payloads.

## Algorithm & Stages

Each 64 KiB (`65,536`-byte) structured payload consists of 1,024 deterministic 64-byte records mixing record headers, skewed ASCII-like identifiers, centered telemetry deltas, structural padding, and a high-entropy 8-byte tail across a 256-symbol byte alphabet:

1. **Symbol Histogram (`normalize_counts`)**: Counts byte frequencies over all 65,536 bytes.
2. **Normalized Count Table (`TABLE_LOG = 11`, `TABLE_SIZE = 2048`)**: Scales active symbol counts proportionally to sum to `2048` with a minimum-1 floor per active symbol and deterministic largest-remainder adjustment, then packs/unpacks the 256 12-bit counts into a 384-byte serialized block header.
3. **Zstd Spread & Table Construction (`spread_symbols`, `build_enc_table`, `build_dec_table`)**: Spreads symbols across `2048` states using the coprime Zstd step `(2048 >> 1) + (2048 >> 3) + 3 = 1283`, builds the encoding state/threshold tables, and independently reconstructs the decoding table from the serialized header.
4. **Reverse-Order Bitstream Encode & LIFO Decode (`encode_block`, `decode_block`)**: Encodes all 65,536 bytes in reverse order into an LSB-first bitstream terminated with the final 11-bit state and a Zstd sentinel `1` bit, then decodes forward in LIFO bit order and verifies exact terminal state (`u == 0`, all bits consumed) and byte-for-byte round-trip parity.

## Workload Scales & Expected Checksums

- **`1x` (`--scale 1`, default)**: `4` blocks × `65,536` bytes = `262,144` payload bytes (`202,044` compressed bytes including headers, `1,604,038` bitstream bits)
  ```text
  comp_zstd_fse_compress scale=1 blocks=4 payload_bytes=262144 comp_bytes=202044 comp_bits=1604038 table_log=11 blocks_ok=4 state_ok=4 roundtrip_ok=1 mismatches=0 raw_fnv64=a3792e6862ad5737 comp_fnv64=f5c29ca9a8776fa0 dec_fnv64=a3792e6862ad5737
  ```
- **`4x` (`--scale 4`)**: `16` blocks × `65,536` bytes = `1,048,576` payload bytes (`807,844` compressed bytes including headers, `6,413,544` bitstream bits)
  ```text
  comp_zstd_fse_compress scale=4 blocks=16 payload_bytes=1048576 comp_bytes=807844 comp_bits=6413544 table_log=11 blocks_ok=16 state_ok=16 roundtrip_ok=1 mismatches=0 raw_fnv64=52363c1c0994e8d8 comp_fnv64=f7f948f5b739f1d5 dec_fnv64=52363c1c0994e8d8
  ```

## Build & Verify

```sh
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -march=native -Wall -Wextra -Werror \
  benchmarks/c_vs_zed/comp_zstd_fse_compress/comp_zstd_fse_compress.c \
  -o /tmp/comp_zstd_fse_compress_c -lm

# Pure-Zed AOT (with Perceus zero-leak strict verification)
zedc fmt --check benchmarks/c_vs_zed/comp_zstd_fse_compress/comp_zstd_fse_compress.zed
zedc check benchmarks/c_vs_zed/comp_zstd_fse_compress/comp_zstd_fse_compress.zed
zedc emit-obj benchmarks/c_vs_zed/comp_zstd_fse_compress/comp_zstd_fse_compress.zed /tmp/comp_zstd_fse_compress.o
gcc -O2 /tmp/comp_zstd_fse_compress.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/comp_zstd_fse_compress_zed

# Bit-exact parity (1x and 4x)
diff -u <(/tmp/comp_zstd_fse_compress_c --scale 1) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/comp_zstd_fse_compress_zed --scale 1)
diff -u <(/tmp/comp_zstd_fse_compress_c --scale 4) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/comp_zstd_fse_compress_zed --scale 4)
```
