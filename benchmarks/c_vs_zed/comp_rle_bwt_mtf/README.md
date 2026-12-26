# bzip2-Style BWT + MTF + Zero-Run RLE Benchmark (`comp_rle_bwt_mtf`)

Deterministic, bit-exact C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) vs. pure-Zed
(`PortCaps = []`) benchmark implementing a bzip2-style Burrows-Wheeler Transform (BWT) +
Move-To-Front (MTF) + bijective base-2 zero-run RLE (`RUNA`/`RUNB`) forward and exact
inverse round-trip pipeline over 16 KiB (`16,384`-byte) structured text blocks.

## Pipeline Stages

Each 16 KiB block is deterministically generated from a per-block LCG seed, rotating across
four structured text archetypes (HTTP access logs, CSV sensor telemetry, INI service stanzas,
and repeated technical prose):

1. **Forward BWT (`bwt_forward`)**: Cyclic prefix-doubling radix suffix sort over `N = 16,384`
   bytes (`BLOCK_MASK = 16,383`) with early termination once all `N` rank classes are unique.
   Produces the last column `bwt[i] = raw[(sa[i] - 1) & 16383]`, `primary_idx`, and doubling
   round count.
2. **Forward MTF (`mtf_forward`)**: Standard 256-entry Move-To-Front transform converting
   BWT context clusters into dense runs of `0` indices.
3. **Bijective Base-2 Zero-Run RLE (`zrle_encode`)**: Encodes maximal runs of `k >= 1`
   consecutive `0`s into `RUNA = 0` and `RUNB = 1` digits via `(rem - 1) & 1` / `(rem - 1) >> 1`
   and shifts non-zero MTF indices `v` (`1..255`) to `v + 1` (`2..256`).
4. **Exact Inverse RLE (`zrle_decode`)**: Reconstructs `dmtf[0..N]` from the `RUNA`/`RUNB`
   stream using `run += (sym + 1) * pow2` and verifies exact length `== 16,384` with zero
   overflow errors.
5. **Exact Inverse MTF (`mtf_decode`)**: Reconstructs `dbwt[0..N]` with the identical 256-entry
   alphabet table.
6. **Exact Inverse BWT (`bwt_inverse`)**: Rebuilds the `O(N)` LF-mapping table from byte
   histograms and walks `16,384` backward steps from `primary_idx` to recover `rec[0..N]`.
7. **Verification & Checksums**: Verifies byte-for-byte `raw[i] == rec[i]` (`mismatches = 0`)
   and computes split-32 64-bit FNV-1a hashes (`raw_fnv64`, `zrle_fnv64`, `rec_fnv64`).

## Workload Scales & Expected Checksums

- **`1x` (`--scale 1`, default)**: `64` blocks x `16,384` bytes = `1,048,576` raw bytes
  (`273,518` ZRLE symbols, `26.0%` of raw size, `45,239` zero runs, max zero run `941`)
  ```text
  comp_rle_bwt_mtf scale=1 blocks=64 raw_bytes=1048576 zrle_syms=273518 milli_ratio=260 zero_runs=45239 max_zrun=941 runa=64283 runb=37098 bwt_rounds=438 mismatches=0 ok=1 raw_fnv64=b10f81607dfa6d44 zrle_fnv64=e21b356a725a24c7 rec_fnv64=b10f81607dfa6d44
  ```
- **`4x` (`--scale 4`)**: `256` blocks x `16,384` bytes = `4,194,304` raw bytes
  (`1,094,719` ZRLE symbols, `26.1%` of raw size, `180,994` zero runs, max zero run `944`)
  ```text
  comp_rle_bwt_mtf scale=4 blocks=256 raw_bytes=4194304 zrle_syms=1094719 milli_ratio=261 zero_runs=180994 max_zrun=944 runa=257431 runb=148734 bwt_rounds=1751 mismatches=0 ok=1 raw_fnv64=a0674d4d26651c2c zrle_fnv64=e9d771c1c68dfef9 rec_fnv64=a0674d4d26651c2c
  ```

## Build & Verify

```sh
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
  benchmarks/c_vs_zed/comp_rle_bwt_mtf/comp_rle_bwt_mtf.c \
  -o /tmp/comp_rle_bwt_mtf_c -lm

# Pure-Zed AOT (with Perceus zero-leak strict verification)
/tmp/zedc fmt --check benchmarks/c_vs_zed/comp_rle_bwt_mtf/comp_rle_bwt_mtf.zed
/tmp/zedc check --deny-warnings --dot-assign \
  benchmarks/c_vs_zed/comp_rle_bwt_mtf/comp_rle_bwt_mtf.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/comp_rle_bwt_mtf/comp_rle_bwt_mtf.zed \
  /tmp/comp_rle_bwt_mtf.o
gcc -no-pie /tmp/comp_rle_bwt_mtf.o /tmp/rt_shim.o /tmp/main_shim.o \
  -o /tmp/comp_rle_bwt_mtf_zed -lpthread -ldl -lm

# Bit-exact parity (normal + strict zero-leak)
diff -u <(/tmp/comp_rle_bwt_mtf_c) <(/tmp/comp_rle_bwt_mtf_zed)
diff -u <(/tmp/comp_rle_bwt_mtf_c) \
  <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/comp_rle_bwt_mtf_zed)
```
