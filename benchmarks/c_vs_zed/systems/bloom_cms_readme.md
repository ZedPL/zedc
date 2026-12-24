# Blocked Bloom Filter + Count-Min Sketch Streaming Telemetry (`bloom_cms`)

## Overview

`bloom_cms` benchmarks high-throughput streaming telemetry ingestion and query processing in C99 (`bloom_cms.c`) and 100% pure idiomatic Zed (`bloom_cms.zed`, `PortCaps = []`). It combines two classic probabilistic streaming data structures:

1. **Cache-Line-Blocked 64-bit Bloom Filter**
   - `4,096` blocks × `512` bits (`64` bytes per block = 1 x86-64 cache line, `256 KiB` total, `2,097,152` bits).
   - Every insert and membership probe hashes a 64-bit flow key with `h1 = fmix64(key)` and `h2 = splitmix64_mix(key ^ 0x9e3779b97f4a7c15)`, selects a single cache-line block `blk = h1 & 4095`, and sets/tests `K = 6` bit positions within that single 512-bit block.
   - In C99, each block is `8 × uint64_t`; in Pure-Zed, each block is stored as `16 × uint32_t`-masked `int` limbs (`0..0xFFFFFFFF`) for bit-exact 512-bit layout without signed 64-bit overflow or BigInt promotion.

2. **4-Row Count-Min Sketch (CMS)**
   - `4` rows × `4,096` counters (`16,384` total 64-bit counters, `128 KiB`).
   - Uses 4 independent 12-bit column indices extracted from `(h1, h2)` (`(h1 >> 40) & 4095`, `(h1 >> 52) & 4095`, `(h2 >> 27) & 4095`, `(h2 >> 39) & 4095`).
   - Supports weighted increments (`wt in 1..4`) and conservative point-query estimation (`min` across the 4 rows).

3. **Deterministic Zipfian Telemetry Stream**
   - Driven by a SplitMix64 PRNG seeded with `0x243f6a8885a308d3` and an integer-only piecewise inverse-CDF Zipfian rank sampler over `70,996` flow ranks mapped to 64-bit flow keys via MurmurHash3 `fmix64(rank + 1)`.
   - Event mix per step (`op = (u >> 40) & 7`):
     - `50%` (`op < 4`): Bloom insert + CMS weighted update (`wt = ((u >> 43) & 3) + 1`).
     - `25%` (`op in 4..5`): Membership query (Bloom check -> CMS frequency estimate if hit); when `op == 5`, also probes a guaranteed-unseen negative key `fmix64(1000000 + i)` to track Bloom false positives (`bloom_fp`).
     - `25%` (`op in 6..7`): Heavy-hitter query (Bloom check -> CMS estimate >= `hh_thresh`, where `hh_thresh = max(16, events / 1024)`).
   - After the stream, performs a 64-key top-rank audit (`rank = 0..63`) and folds all query estimates, heavy-hitter keys, and summary counters into a 64-bit FNV-1a checksum (`offset = 0xcbf29ce484222325`, `prime = 0x00000100000001b3`).

## Input Parameters & Scaling

CLI argument `argv[1]` supports both scale multipliers (`<= 256`) and explicit event counts (`> 256`):

| Scale | CLI Arg (`multiplier` / `explicit`) | Events (`N`) | Heavy-Hitter Threshold | Complexity |
| :--- | :--- | ---: | ---: | :--- |
| `1x` (default) | `1` or `32768` | `32,768` | `32` | `O(N)` |
| `8x` | `8` or `262144` | `262,144` | `256` | `O(N)` |

Fixed structure parameters:
- `BLOOM_BLOCKS = 4096` (`512` bits/block, `6` hash probes/block)
- `CMS_ROWS = 4`, `CMS_WIDTH = 4096` (`16,384` counters)

## Build & Verification Commands

```bash
# C99 reference
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/systems/bloom_cms.c -o bloom_cms_c

# Pure-Zed native object + runtime shim
zedc emit-obj benchmarks/c_vs_zed/systems/bloom_cms.zed bloom_cms_zed.o
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c zed/selfhost/stage1_driver/rt_shim.c -o rt_shim.o
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c main_shim.c -o main_shim.o
gcc -no-pie -Wl,--build-id=none main_shim.o rt_shim.o bloom_cms_zed.o -o bloom_cms_zed -lm

# Strict RC-leak & trap verification + bit-identical parity
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./bloom_cms_zed 1
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./bloom_cms_zed 8
```

## SHA-256 & 64-bit FNV-1a Parity Log

### `1x` Scale (`32,768` events)

```text
bench=bloom_cms events=32768 blocks=4096 cms_rows=4 cms_width=4096
result inserts=16371 queries=16397 bloom_hits=11985 bloom_fp=0 hh_hits=2895 freq_sum=1901339 hh_freq_sum=919409 fnv64=327f62a13629c4f0
```

- **C99 stdout SHA-256**: `aae56e367e3f845216650550b2487e413770122888eb17fbff4c65365a953b6b`
- **Pure-Zed stdout SHA-256**: `aae56e367e3f845216650550b2487e413770122888eb17fbff4c65365a953b6b`
- **64-bit FNV-1a**: `327f62a13629c4f0` (bit-identical)
- **Zed Strict Runtime (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`)**: PASS (0 RC leaks, 0 traps)

### `8x` Scale (`262,144` events)

```text
bench=bloom_cms events=262144 blocks=4096 cms_rows=4 cms_width=4096
result inserts=131038 queries=131106 bloom_hits=114354 bloom_fp=0 hh_hits=22733 freq_sum=117207630 hh_freq_sum=56458784 fnv64=e62a2088472c7095
```

- **C99 stdout SHA-256**: `0836d61dd1b3e24e187a4510a9b4373fdd158fb26aa2de2aa6cf4c7203b257d8`
- **Pure-Zed stdout SHA-256**: `0836d61dd1b3e24e187a4510a9b4373fdd158fb26aa2de2aa6cf4c7203b257d8`
- **64-bit FNV-1a**: `e62a2088472c7095` (bit-identical)
- **Zed Strict Runtime (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`)**: PASS (0 RC leaks, 0 traps)

### Scaling & Style Summary

- **C99 `1x -> 8x` wall-clock scaling**: `5.81 ms -> 31.00 ms` (`5.33x`, linear `O(N)`)
- **Pure-Zed `1x -> 8x` wall-clock scaling**: `70.07 ms -> 529.33 ms` (`7.55x`, linear `O(N)`, `<= 9.0x` gate)
- **Pure-Zed style gates**: `366` LOC (`<= 500`), max line width `106` cols (`<= 110`), max function `76` LOC (`<= 80`), `PortCaps = []`, canonical `zedc fmt` clean.
