# `db_lsm_bloom_compaction` — LSM-Tree SSTable Block Index + Split-Block Bloom Filter + K-Way Compaction Benchmark

Deterministic C99 vs Pure Zed (`PortCaps = []`) storage-engine benchmark with 100% bit-exact output parity and strict zero-leak execution.

## Algorithm & Workload

Each round (`scale` rounds total; default `1`, range `1..16`) executes four stages:

1. **Sorted SSTable Run & Block-Index Build (`4 runs x 16,384 keys = 65,536 entries`)**:
   - Generates 4 strictly ascending SSTable runs (`L0..L3`, run `0` newest) with deterministic LCG key deltas (`step in {1..4}` for realistic multi-run key shadowing and miss gaps) and `~6.25%` tombstones (`val = -1`).
   - Partitions each run into `256` data blocks of `64` keys and builds a `256`-entry min/max fence-key block index per run.
2. **Split-Block Bloom Filter (SBBF) Construction**:
   - Builds one cache-line Split-Block Bloom Filter per SSTable run: `1,024` blocks x `256` bits (`8 x 32-bit` lanes = `16 bits/key`), using deterministic 32-bit avalanche hashing and 8 odd 24-bit lane salts (`~0.10%` empirical false-positive rate).
3. **64k Point-Lookup Probes (`65,536` queries)**:
   - Evaluates 50% existing-key lookups and 50% uniform key-space lookups across `L0 -> L1 -> L2 -> L3`.
   - Each run checks the SBBF first (recording rejections), then performs fence-key range pruning, binary search over the `256`-entry block index, and binary search inside the `64`-key data block, respecting newest-run shadowing and tombstones.
4. **4-Way Tournament-Tree Compaction & Oracle Verification**:
   - Merges all 4 sorted runs (`65,536` entries) with a 4-leaf tournament tree (`tree[1..7]`), breaking key ties by newest run index (`a < b`), deduplicating shadowed versions, and dropping bottom-level tombstones.
   - Verifies strict output monotonicity, entry conservation (`comp_out + dedup + tomb_drop == 65,536`), and stride-16 point-lookup equivalence against the compacted table (`oracle_err = 0`), folding all results into a split-32 64-bit FNV-1a digest (`fnv64`).

## Input Scales & Expected Checksums

CLI argument: positional `<scale>` or `--scale <scale>` (`1..16`, default `1`).

| Scale | Found | Tomb Hits | Misses | SBBF Rejects | SBBF FP | Compacted Out | Dedup | Tomb Drop | `oracle_err` | `fnv64` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `1x` (`1`) | `54948` | `3667` | `6921` | `73538` | `70` | `33623` | `29701` | `2212` | `0` | `299e7f1151badb25` |
| `4x` (`4`) | `220648` | `14225` | `27271` | `292890` | `353` | `134303` | `119030` | `8811` | `0` | `a2bb509be7ab4204` |
| `8x` (`8`) | `440084` | `28992` | `55212` | `588102` | `704` | `268274` | `238205` | `17809` | `0` | `b5d4396b4fa2ad6c` |

## Build & Verify

```sh
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -march=native -Wall -Wextra -Werror \
    db_lsm_bloom_compaction.c -o bench_c -lm

# Pure Zed (PortCaps = [])
zedc fmt --check db_lsm_bloom_compaction.zed
zedc check db_lsm_bloom_compaction.zed
zedc emit-obj db_lsm_bloom_compaction.zed bench_zed.o
gcc -O2 -no-pie -fno-strict-aliasing main_shim.o rt_shim.o bench_zed.o -o bench_zed -lpthread -ldl

# Bit-exact parity (1x, 4x, 8x) + strict zero-leak verification
./bench_c 1 > c_1x.out && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./bench_zed 1 > z_1x.out && diff -u c_1x.out z_1x.out
./bench_c 4 > c_4x.out && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./bench_zed 4 > z_4x.out && diff -u c_4x.out z_4x.out
./bench_c 8 > c_8x.out && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./bench_zed 8 > z_8x.out && diff -u c_8x.out z_8x.out
```
