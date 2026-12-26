# Canonical Huffman Tree Build & Bitstream Round-Trip Benchmark (`comp_huffman_canonical`)

Deterministic, bit-exact C99 (`-O3 -ffp-contract=off -lm`) vs. pure-Zed (`PortCaps = []`) benchmark implementing a full canonical Huffman coder over 64 KiB structured payloads.

## Algorithm & Stages

Each 64 KiB (`65,536`-byte) payload block uses a deterministic workload: blocks with `blk % 4 != 3` emit 1,024 structured 64-byte records (headers, skewed ASCII-like identifiers, centered telemetry deltas, padding, and an 8-byte high-entropy tail), while blocks with `blk % 4 == 3` emit a steep geometric distribution whose unconstrained Huffman tree depth exceeds `MAX_BITS = 12`, exercising length-limiting on every 4th block.

1. **Frequency Histogram**: Counts 256-symbol byte frequencies over all 65,536 bytes while accumulating a 64-bit FNV-1a raw checksum.
2. **Min-Heap Huffman Tree Build (`build_code_lengths`)**: Inserts all active symbols into a deterministic binary min-heap keyed by `(freq << 10) + node_id`, merges the two lowest-frequency nodes until a single root remains, and computes exact leaf depths from parent pointers.
3. **Kraft-Budget Length Limiting (`MAX_BITS = 12`, `LUT_SIZE = 4096`)**: Clamps leaf depths exceeding `12` bits, sorts active symbols ascending by `(freq, sym)`, repairs oversubscribed Kraft sums by lengthening lowest-frequency symbols `< 12` bits, and tightens undersubscribed Kraft sums by shortening highest-frequency symbols until $\sum 2^{12 - L_s} = 4096$.
4. **Canonical Codebook & Header Serialization (`assign_canonical_codes`)**: Assigns RFC 1951 canonical MSB-first bit codes from per-length counts and packs all 256 4-bit code lengths into a 128-byte block header.
5. **64 KiB Bitstream Encode & Table-Driven Decode (`encode_block`, `decode_block`)**: Packs all 65,536 symbols into an MSB-first bitstream, independently unpacks the 128-byte header, builds a flat 4,096-entry single-lookup decoding table (`(sym << 4) | len`), decodes all 65,536 bytes in O(1) per symbol, and verifies exact Kraft completeness (`kraft_ok`) and byte-for-byte FNV-1a 64-bit round-trip parity.

## Workload Scales & Expected Checksums

- **`1x` (`--scale 1`, default)**: `4` blocks × `65,536` bytes = `262,144` payload bytes (`167,464` compressed bytes including headers, `1,335,596` bitstream bits, `1` length-clamped block)
  ```text
  comp_huffman_canonical scale=1 blocks=4 payload_bytes=262144 comp_bytes=167464 comp_bits=1335596 max_bits=12 clamped_blocks=1 blocks_ok=4 kraft_ok=4 roundtrip_ok=1 mismatches=0 raw_fnv64=824f73805c555754 comp_fnv64=cf1b26cd8199ec07 dec_fnv64=824f73805c555754
  ```
- **`4x` (`--scale 4`)**: `16` blocks × `65,536` bytes = `1,048,576` payload bytes (`670,237` compressed bytes including headers, `5,345,442` bitstream bits, `4` length-clamped blocks)
  ```text
  comp_huffman_canonical scale=4 blocks=16 payload_bytes=1048576 comp_bytes=670237 comp_bits=5345442 max_bits=12 clamped_blocks=4 blocks_ok=16 kraft_ok=16 roundtrip_ok=1 mismatches=0 raw_fnv64=4492c5b5b35fa7f5 comp_fnv64=bbedcb46d1f807e0 dec_fnv64=4492c5b5b35fa7f5
  ```
- **`8x` (`--scale 8`)**: `32` blocks × `65,536` bytes = `2,097,152` payload bytes (`1,340,112` compressed bytes including headers, `10,687,998` bitstream bits, `8` length-clamped blocks)
  ```text
  comp_huffman_canonical scale=8 blocks=32 payload_bytes=2097152 comp_bytes=1340112 comp_bits=10687998 max_bits=12 clamped_blocks=8 blocks_ok=32 kraft_ok=32 roundtrip_ok=1 mismatches=0 raw_fnv64=38f0df97849077ff comp_fnv64=37598c6690a5b5c7 dec_fnv64=38f0df97849077ff
  ```

## Build & Verify

```sh
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
  benchmarks/c_vs_zed/comp_huffman_canonical/comp_huffman_canonical.c \
  -o /tmp/comp_huffman_canonical_c -lm

# Pure-Zed AOT (with Perceus zero-leak strict verification)
/tmp/zedc fmt --check benchmarks/c_vs_zed/comp_huffman_canonical/comp_huffman_canonical.zed
/tmp/zedc check benchmarks/c_vs_zed/comp_huffman_canonical/comp_huffman_canonical.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/comp_huffman_canonical/comp_huffman_canonical.zed /tmp/comp_huffman_canonical.o
gcc -O2 /tmp/comp_huffman_canonical.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/comp_huffman_canonical_zed

# Bit-exact parity (1x, 4x, and 8x)
diff -u <(/tmp/comp_huffman_canonical_c --scale 1) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/comp_huffman_canonical_zed --scale 1)
diff -u <(/tmp/comp_huffman_canonical_c --scale 4) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/comp_huffman_canonical_zed --scale 4)
diff -u <(/tmp/comp_huffman_canonical_c --scale 8) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/comp_huffman_canonical_zed --scale 8)
```
