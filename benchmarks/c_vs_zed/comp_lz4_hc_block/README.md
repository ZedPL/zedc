# `comp_lz4_hc_block`

LZ4-HC Hash-Chain Sliding-Window Block Compressor + Exact Lossless Decompressor benchmark comparing strict C99 (`-std=c99 -O3 -ffp-contract=off -march=native`) against idiomatic Pure Zed (`PortCaps = []`).

## Algorithm & Workload
- **Payload**: Deterministic `128 KiB` (`131,072` bytes) per block mixing structured JSON telemetry records (`{"seq":...,"svc":"edge-N","reg":"us-west-M","ok":true,"us":...}`), structured binary frames (`LZ4H` magic, repeating 32-bit motifs, and RLE/ramp runs that exercise overlapping `offset < match_len` copies), and high-entropy pseudo-random literal bursts.
- **LZ4-HC Hash-Chain Match Finder**:
  1. 4-byte multiplicative hash (`2654435761`, 12-bit table, `HASH_SIZE = 4096`) over a `64 KiB` sliding window (`WIN_SIZE = 65536`, `MAX_DIST = 65535`).
  2. Monotone `insert_upto` hash-chain maintenance with chain walk cap `CHAIN_LIMIT = 48`, fast mismatch-byte rejection at `best_len`, early exit at `GOOD_MATCH = 128`, and 1-step lazy match evaluation (`pos + 1` adopted whenever `m1.best_len > m0.best_len`).
  3. Standard LZ4 block token/literal/offset encoding (`MIN_MATCH = 4`, `LAST_LITERALS = 5`, `MF_LIMIT = 12`, extended `255`-byte literal and match lengths, 16-bit little-endian match offsets).
- **Exact Lossless Decompressor & Verification**:
  - Decodes every compressed block back to `131,072` bytes (using byte-by-byte match copy for overlapping RLE matches), verifies byte-for-byte equality against the original payload (`verify_err = 0`), and accumulates split-32 unsigned 64-bit FNV-1a digests over raw input (`raw_fnv`), compressed stream (`comp_fnv`), and decoded output (`dec_fnv`).

## Workload Scales
Pass positional `<scale>` or `--scale <scale>` (`1..16`, default `1`; `blocks = scale * 8`):
- `1x`: `8` blocks (`1,048,576` raw bytes -> `327,100` compressed bytes, `3.21x` ratio)
- `4x`: `32` blocks (`4,194,304` raw bytes -> `1,312,135` compressed bytes, `3.20x` ratio)

## Build & Run
```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -march=native -Wall -Wextra -Werror \
    comp_lz4_hc_block.c -o bench_c -lm

# Pure Zed (stage2_o3 compiler)
zedc fmt --check comp_lz4_hc_block.zed
zedc check --deny-warnings --dot-assign comp_lz4_hc_block.zed
zedc emit-obj comp_lz4_hc_block.zed bench_zed.o
gcc -no-pie bench_zed.o rt_shim.o main_shim.o -o bench_zed -lpthread -ldl -lm

# Verify bit-exact parity & strict zero-leak execution
./bench_c 1 > c_1x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./bench_zed 1 > zed_1x.out
diff -u c_1x.out zed_1x.out
```

## Expected Deterministic Output
- **`1x` (`scale=1`, `blocks=8`, `1 MiB`)**:
  ```text
  comp_lz4_hc_block scale=1 blocks=8 block_bytes=131072 raw_bytes=1048576 comp_bytes=327100 matches=37845 lazy_wins=10880 literals=192999 chain_steps=3192164 verify_err=0 raw_fnv=b97dfb176248c029 comp_fnv=9ae6b77f555a1462 dec_fnv=b97dfb176248c029
  ```
- **`4x` (`scale=4`, `blocks=32`, `4 MiB`)**:
  ```text
  comp_lz4_hc_block scale=4 blocks=32 block_bytes=131072 raw_bytes=4194304 comp_bytes=1312135 matches=151206 lazy_wins=43521 literals=776206 chain_steps=12803428 verify_err=0 raw_fnv=7dde08b4faa8ddc2 comp_fnv=0dc5d77cf12193ab dec_fnv=7dde08b4faa8ddc2
  ```
