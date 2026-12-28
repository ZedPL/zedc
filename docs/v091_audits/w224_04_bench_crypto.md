# Wave 224.04 Audit: Crypto Benchmarks (`SHA-256`, `BLAKE3`, `ChaCha20`, `AES`, `Merkle`) — `@cryptosafe` Constant-Time IR & C Parity

- **Task ID**: `w224_04_bench_audit_crypto_sha_aes`
- **Target Repositories**:
  - `ZedPL/zed-benchmarks` (`HEAD` `c026069c3933008c009d7cb5172301ff3b9f7583`)
  - `ZedPL/zedc` (`HEAD` `e66c5a81214c2c67079b8cd8c747d0f20b8186ee`)
- **Compiler Audited**: `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **C Reference Toolchain**: `gcc` (`-std=c11 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror`)

---

## 1. Executive Summary & Inventory Matrix

All three cryptographic benchmarks in `ZedPL/zed-benchmarks` (`crypto_sha256_blake3`, `cryptosafe_chacha20`, `crypto_tls_shootout`) pass `s1_v25 check` and `s1_v25 emit-obj` cleanly, and their C11 baselines compile warning-free and pass all official NIST/RFC/BLAKE3 test vectors. However, static inspection of source + compiler IR passes + `objdump -dr` disassembly of emitted x86-64 object files reveals **six high-impact constant-time IR, codegen, and C-parity defects**, plus an **inventory gap** for standalone AES and SHA-256 Merkle benchmarks in `ZedPL/zed-benchmarks`.

| Algorithm Family | `ZedPL/zed-benchmarks` Path | `ZedPL/zedc` Fallback Path | `@cryptosafe` Fns | `#secret` Params | `s1_v25 check` / `emit-obj` | Key Audit Verdict |
|---|---|---|---|---:|---|---|
| **SHA-256** | `benchmarks/crypto_sha256_blake3/{c/main.c, zed/sha256.zed}` | `benchmarks/c_vs_zed/crypto_sha256_block/` | 5 (`zed-benchmarks`) / 0 (`zedc`) | 0 | PASS / PASS (276,432 B) | **FAIL (CT IR + Parity)**: bare `@cryptosafe`, `s1_int_*_slow` + `s1_box_alloc`, 0 `ror`, 33% extra schedule work, CLI/exit drift |
| **BLAKE3** | `benchmarks/crypto_sha256_blake3/zed/main.zed`, `benchmarks/crypto_tls_shootout/zed/w2_blake3.zed` | `benchmarks/c_vs_zed/crypto_blake3_merkle/` | 5 + 5 (`zed-benchmarks`) / 0 (`zedc`) | 0 | PASS / PASS | **FAIL (CT IR)**: `s1_int_div_slow` + `s1_int_mod_slow` inside `@cryptosafe b3_chunk_cv`, 56–71 `s1_box_alloc`/compress, 0 `ror` |
| **ChaCha20 (+Poly1305)** | `benchmarks/cryptosafe_chacha20/zed/main.zed`, `benchmarks/crypto_tls_shootout/zed/w1_chacha20_poly1305.zed` | `benchmarks/c_vs_zed/crypto_chacha20_poly1305/` | 3 + 10 (+5 `util.zed`) | 0 | PASS / PASS (29,800 B / 189,632 B) | **FAIL (CT IR + Parity)**: 80–91 `s1_box_alloc`/block contradicting zero-alloc docs, 100% `s1_int_*_slow`, 0 `rol`, CLI negative-int drift |
| **AES / AES-256-GCM** | **ABSENT** (`0` files in `zed-benchmarks`) | `benchmarks/c_vs_zed/systems/aes_gcm.{c,zed}` | 0 (`zedc`) | 0 | PASS / PASS (455,000 B) | **GAP + FAIL**: missing from `zed-benchmarks`; `zedc` reference is table-free algebraic GF($2^8$)/GF($2^{128}$) but has `cryptosafe=0` (no epilogue scrub, non-CT opt pipeline) |
| **Merkle Trees** | `benchmarks/crypto_sha256_blake3/zed/main.zed` (`b3_hash` CV stack only) | `benchmarks/c_vs_zed/sha256_merkle/`, `benchmarks/c_vs_zed/crypto_blake3_merkle/` | 0 on Merkle drivers | 0 | PASS / PASS (194,560 B / 387,360 B) | **GAP + FAIL**: standalone SHA-256 Merkle absent from `zed-benchmarks`; `b3_hash` and both `zedc` Merkle benchmarks have `cryptosafe=0` and exceed 500 LOC (`854` / `1530` LOC) |

---

## 2. Cross-Cutting `s1_v25` `@cryptosafe` IR & Codegen Findings

### Finding IR-01 (Critical): All 49 `@cryptosafe` Functions in `ZedPL/zed-benchmarks` Are Bare (`0` `#secret` Annotations) — Taint Verification Is Vacuously Bypassed

- **Compiler evidence**:
  - `zed/backend/x64_full/ir_validate.zed:412-418` (`ir_cryptosafe_bare_warning`): emits `W_CRYPTOSAFE_BARE` when `fn.secret` has no non-zero entries.
  - `zed/backend/x64_full/ir_validate.zed:432-435` (`ir_validate_with_dom_for_abi`): sets `taint = if has_sec then ir_propagate_secret(fn) else fill_ints(fn.ops.len, 0);`. When `has_sec == false`, every instruction's taint is `0`, so `ir_cryptosafe_violation_msg(fn, taint)` returns `""` vacuously.
  - `zed/backend/mop_verify/cryptosafe_doit.zed:6-14`: variable-time opcodes (`div`, `sdiv`, `udiv`, `rem`, `varShift`), secret branches (`#secretBranch`), and secret addresses (`#secretAddress`) only fail closed when an operand carries `#secret` taint.
- **Benchmark evidence**:
  - `crypto_sha256_blake3`: `10` `@cryptosafe` functions (`zed/sha256.zed:96,100,104,114,124`; `zed/main.zed:53,67,143,156,175`), `0` `#secret` parameters.
  - `cryptosafe_chacha20`: `3` `@cryptosafe` functions (`zed/main.zed:151,174,215`), `0` `#secret` parameters.
  - `crypto_tls_shootout`: `36` `@cryptosafe` functions (`zed/util.zed:19,23,30,37,41`; `zed/w1_chacha20_poly1305.zed:71,85,116,144,173,205,258,299,334,371`; `zed/w2_blake3.zed:82,96,127,148,194`; `zed/fe25519.zed:30,45,60,111,181,246,254,258,266,281,313,330,348`; `zed/w3_x25519.zed:11,20,68`), `0` `#secret` parameters.
- **Impact**: Real non-CT constructs inside `@cryptosafe` (e.g., `div` in `b3_chunk_cv`, conditional branches in `load_le32_pad` and `get_byte`, 7-way `match` in `scalar_bit`) pass `s1_v25 check` without rejection.

### Finding IR-02 (Critical): `@cryptosafe` Unconditionally Skips BigInt-Elimination, Inlining, SROA, and Bitwise-Idiom Passes — Lowering Every Inner Op to Variable-Time `s1_int_*_slow` + `s1_box_alloc`

- **Compiler evidence**:
  - `zed/selfhost/stage1_driver/ir_opt_bigint_elim.zed:5,128,153,246`, `ir_opt_bigint_elim_bit64.zed:371`, `ir_opt_bigint_elim_range.zed:187`, `ir_opt_bigint_elim_param_seed.zed:55,84,179,359`, `ir_opt_bigint_elim_refine_seed.zed:25,31,49,130`, `ir_opt_bigint_elim_rewrite.zed:109,263,278,379`: all skip `irf.cryptosafe == true` verbatim.
  - `zed/selfhost/stage1_driver/ir_opt_inline.zed:106,126,192-193,379,398` and `ir_opt_inline_multi.zed:32`: skip inlining whenever caller or callee has `cryptosafe == true`.
- **Disassembly evidence (`objdump -dr` on `s1_v25 emit-obj` outputs)**:
  - **Zero hardware rotates** (`rol`/`ror = 0`) across all three compiled object files (`sha256_blake3.o`, `chacha20.o`, `tls_shootout.o`), despite every algorithm being ARX/rotate-dominated.
  - **100% boxed/tagged runtime arithmetic**: every `+`, `*`, `&`, `|`, `^`, `<<`, `>>`, `<` inside `@cryptosafe` lowers to out-of-line runtime calls (`s1_int_add_slow`, `s1_int_mul_slow`, `s1_int_bitand`, `s1_int_bitxor`, `s1_int_bitor`, `s1_int_shl`, `s1_int_shr`, `s1_int_cmp_slow`, `s1_int_dup`, `s1_int_drop`). Those runtime helpers branch on fixnum vs. heap-BigInt tags, breaking DOIT constant-time guarantees at the runtime-helper boundary and destroying C parity.
  - **Per-round heap allocations inside `@cryptosafe`**: because inlining + SROA are skipped, every `@cryptosafe` helper returning a struct or tuple allocates on the heap via `s1_box_alloc` and frees via `s1_rc_drop` on every call — directly contradicting README/docstring claims of "zero heap allocation inside the compression loops".

### Finding IR-03 (Positive Verification): `s1_v25` `@cryptosafe` Epilogue Zeroization Is Active on Both Stack Spill Slots and Registers

- **Disassembly evidence**:
  - `chacha20.o` (`zed$entry$run_blocks`, offsets `0x1ed7..0x1f3a`): zeroes stack spill slots (`movq $0x0, -0x130(%rbp)` .. `-0x140(%rbp)`), zeroes volatile GPRs (`%rdi`, `%rsi`, `%rcx`, `%rdx`, `%r8`–`%r11`), zeroes `%xmm14`/`%xmm15` (`xorpd`), adjusts `%rsp`, and zeroes callee-saved GPRs (`%r15`–`%r12`, `%rbx`) before `pop`/`ret`.
  - `sha256_blake3.o` (`sha256$sha256_compress`, offsets `0x1591..0x15e9`) and `tls_shootout.o` (`util$ct_select`, `w1__chacha20__poly1305$cc_qr`, `w3__x25519$scalar_bit`): emit the same stack + GPR + `%xmm14`/`%xmm15` scrub sequence.
- **Residual caveat**: Heap-allocated boxes returned via `s1_box_alloc` (e.g., `Qr4`, `G4`, `B3State`, `CcState`, `Hash8`) are **not** zeroed upon `s1_rc_drop` inside `@cryptosafe` callers, leaving keystream/state words in slab-allocator memory after return.

---

## 3. Per-Benchmark Detailed Findings (File + Line Numbers)

### 3.1 `benchmarks/crypto_sha256_blake3` (`SHA-256` + `BLAKE3` + `Merkle CV Stack`)

- **Files**: `benchmarks/crypto_sha256_blake3/c/main.c` (351 LOC), `zed/sha256.zed` (237 LOC), `zed/main.zed` (360 LOC).
- **`s1_v25` build**: `functions=31 structs=1 consts=80 blocks=208 insts=1832 cryptosafe=10 main=true`; object size `276,432` bytes.
- **C11 baseline check (`N=1025`)**: `bytes=1025 vectors=ok sha256=bc0b6b10b89b9487a12fda2a8cc13194e7091c217aabf8b92846274026f4bcd0 blake3=d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444`.

#### Constant-Time IR & Codegen Findings
1. **Variable-time `div`/`mod` runtime calls inside `@cryptosafe b3_chunk_cv`**:
   - `zed/main.zed:156-159`: `n_blks = if clen <= BLOCK_LEN { 1 } else { (clen + BLOCK_LEN - 1) div BLOCK_LEN };`
   - `sha256_blake3.o` (`zed$entry$b3_chunk_cv`, 271 insns): emits **`call s1_int_div_slow`** (offset `0x311a`) and **`call s1_int_mod_slow`** (offset `0x312b`), plus `jcc=2, cmov=5`. Because `@cryptosafe` skips `ir_opt_const_divmod_sr`, `div 64` is not strength-reduced to `shr(..., 6)`.
2. **Conditional branches inside `@cryptosafe` byte loaders**:
   - `zed/sha256.zed:100-101` (`get_byte`): `buf[idx] else #outOfBounds -> @sentinel 0` emits `s1_arr_get_checked` + `jne` (`jcc=1`, offset `0x680`).
   - `zed/sha256.zed:114-121` (`load_le32_pad`): four `if i + k < end` branches emit `jcc=4` (`je` at `0x882`, `0x8d0`, `0x928`, `0x993`) and `s1_int_cmp_slow` (4x).
3. **`sha256_compress` (`zed/sha256.zed:124-197`) inner-loop overhead**:
   - `sha256_blake3.o` (`sha256$sha256_compress`, 741 insns): calls `sha256$const$SHA256_K` **twice** (offsets `0xe7a` and `0xf57` — inside the 64-round loop for `SHA256_K.len` on line 151 and `SHA256_K[r]` on line 154!), calls `s1_arr_get_unchecked` (1x/round), calls `sha256$rotr32` out-of-line **10x/round** (640 calls/block, each calling `s1_int_shr`/`s1_int_shl`/`s1_int_bitor`/`s1_int_bitand`), and executes **33 `s1_int_add_slow`**, **16 `s1_int_bitand`**, **10 `s1_int_bitxor`**, **15 `s1_rc_dup`**, **1 `s1_box_alloc`**, and **0 `ror`**.
4. **`b3_compress` (`zed/main.zed:67-140`) heap churn**:
   - `zed$entry$b3_g` (176 insns) allocates a 4-tuple via `s1_box_alloc` (1x) + 4 out-of-line `sha256$rotr32` calls + 14 `s1_int_*` calls.
   - `zed$entry$b3_compress` (546 insns) calls `b3_g` 8x/round (7 rounds = **56 `s1_box_alloc` + 56 `s1_rc_drop` per compression**, plus 1 `Hash8` `s1_box_alloc` and 4 `const$IV_WORDS` cache lookups), contradicting `README.md:5` ("zero heap allocation inside the compression loops").
5. **Unannotated top-level hash & Merkle drivers**:
   - `sha256_hash` (`zed/sha256.zed:217-237`), `build_sha_tail` (`zed/sha256.zed:200-214`), and `b3_hash` (`zed/main.zed:187-233`) lack `@cryptosafe`. `b3_hash` compiles to 1,206 insns with `jcc=113`, `s1_box_alloc=8`, `s1_arr_get_checked=6`, `s1_arr_set_checked_rc=2`, `s1_rc_drop=20`.

#### C-vs-Zed Parity Findings
1. **33% extra SHA-256 message-schedule work in Zed vs. C**:
   - `c/main.c:75-79` computes `w[16..63]` (48 schedule words). `zed/sha256.zed:167-185` computes `wn` on all 64 iterations (`r = 0..63`), wasting 16 schedule expansions (`w[64..79]`) per 64-byte block.
2. **8x input buffer memory footprint**:
   - `c/main.c:332` allocates `uint8_t *buf` (1 byte/elem). `zed/main.zed:291-295` allocates `[int]` (8 bytes/tagged word, 8 MiB for 1 MiB input).
3. **CLI negative-argument & vector-failure exit-code divergence**:
   - `c/main.c:320-326` clamps negative `argv[1]` to `0` via `atol`. `zed/main.zed:298-319` (`parse_nonneg_int`) skips leading non-digits (`'-'`), so `"-10"` parses as `10` instead of `0`.
   - `c/main.c:328-331` prints to `stderr` and exits `1` if `verify_vectors()` fails; `zed/main.zed:347-353` prints `vectors=fail` to `stdout` and exits `0`.

---

### 3.2 `benchmarks/cryptosafe_chacha20` (`ChaCha20` RFC 8439)

- **Files**: `benchmarks/cryptosafe_chacha20/c/main.c` (100 LOC), `zed/main.zed` (323 LOC).
- **`s1_v25` build**: `functions=11 structs=1 consts=33 blocks=59 insts=673 cryptosafe=3 main=true`; object size `29,800` bytes.
- **C11 baseline check (`N=64`)**: `blocks=64 w0=49aac49a w1=ebf18bbd chk=ba9eed2470b08c`.

#### Constant-Time IR & Codegen Findings
1. **Explicit refinement types ignored under `@cryptosafe`**:
   - `zed/main.zed:151-171` (`chacha_qr`) annotates every parameter and intermediate with `int[0..=4294967295]` and states (line 150) "so every op lowers unboxed".
   - `chacha20.o` (`zed$entry$chacha_qr`, 213 insns): `jcc=0, div=0, rol/ror=0`, **36 `s1_int_*` calls** (`s1_int_add_slow`: 4, `s1_int_bitand`: 12, `s1_int_bitxor`: 4, `s1_int_shl`: 4, `s1_int_shr`: 4, `s1_int_bitor`: 4, `s1_int_drop`: 4) + **1 `s1_box_alloc`** (for the 4-tuple return).
2. **80 heap allocations per ChaCha20 block**:
   - `zed/main.zed:215-294` (`run_blocks`, docstring line 214: "zero per-block heap allocation"): `chacha20.o` (`zed$entry$run_blocks`, 525 insns) calls `zed$entry$chacha_qr` **8x** per double-round (with `s1_rc_drop` 8x) across `DOUBLE_ROUNDS = 10`, yielding **80 `s1_box_alloc` + 80 `s1_rc_drop` per 64-byte block**, plus 1 `s1_box_alloc` for `BlockFold`.
3. **`fold_block` (`zed/main.zed:174-211`) boxed multiply/add storm**:
   - `chacha20.o` (`zed$entry$fold_block`, 523 insns): `jcc=0`, **94 `s1_int_*` calls** (`s1_int_mul_slow`: 16, `s1_int_add_slow`: 30, `s1_int_bitand`: 30, `s1_int_drop`: 18).
4. **Redundant `bitAnd(..., MASK32)` on already-bounded `chacha_qr` outputs**:
   - `zed/main.zed:251-266` re-masks `nx0..nx15` with `MASK32` even though `chacha_qr` returns `int[0..=4294967295]`, adding 16 extra `s1_int_bitand` calls per double-round (160 per block) since `@cryptosafe` disables range/redundancy elimination.

#### C-vs-Zed Parity Findings
1. **Algorithmic parity**: Exact match on RFC 8439 §2.3.2 key (`K0..K7`), nonce (`N0..N2`), counter `1..=N`, 10 double-rounds, feedforward addition, and 56-bit rolling checksum (`chk = (chk * 31 + w) & MASK56`).
2. **CLI negative-argument divergence**: Same `parse_nonneg_int` defect (`zed/main.zed:126-147`) vs. `c/main.c:68-74` (`atol` clamps `< 1` to `1`, whereas Zed skips `'-'` so `"-5"` parses as `5`).

---

### 3.3 `benchmarks/crypto_tls_shootout` (`ChaCha20-Poly1305` + `BLAKE3` + `X25519`)

- **Files**: `c/crypto_tls_shootout.c` (447 LOC), `zed/{main,util,w1_chacha20_poly1305,w2_blake3,w3_x25519,fe25519}.zed`.
- **`s1_v25` build**: `functions=46 structs=13 consts=24 blocks=135 insts=3495 cryptosafe=36 main=true`; object size `189,632` bytes.
- **C11 baseline check (`--test`)**:
  - `w1_chacha20_poly1305 n=8 vec_ok=1 tag=97db9b4a2b8fca231ff1746a91b17559`
  - `w2_blake3 n=16 vec_ok=1 hash=1701bc722d7bc679739e7a950e3a362b8ce0dc08cb7271a70894acc2cfd1bdf0`
  - `w3_x25519 n=1 vec_ok=1 pub=422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079`

#### Constant-Time IR & Codegen Findings
1. **ChaCha20-Poly1305 (`zed/w1_chacha20_poly1305.zed`)**:
   - `cc_qr` (line 71): `jcc=0`, calls `util$add32` (4x), `util$rotl32` (4x), `s1_box_alloc` (1x for `Qr4`).
   - `cc_dbl_round` (line 85): `jcc=0`, calls `cc_qr` (8x), `s1_rc_drop` (9x), `s1_box_alloc` (1x for `CcState`).
   - `cc_block` (line 116): 10 double-rounds = **91 `s1_box_alloc` per 64-byte block**, contradicting `w1_chacha20_poly1305.zed:3` ("zero inner heap allocations").
   - `poly_block` (line 173, 501 insns): `jcc=0`, **89 `s1_int_*` calls** (`s1_int_add_slow`: 31, `s1_int_mul_slow`: 26, `s1_int_bitand`: 10, `s1_int_shr`: 10, `s1_int_bitor`: 4, `s1_int_shl`: 3, `s1_int_drop`: 5) + `s1_box_alloc` (1x).
   - `poly_finish` (line 205, 417 insns): `jcc=0`, calls `util$ct_select` (5x) — mathematically equivalent to C's branchless `(g4 >> 63) - 1ULL` (`c/crypto_tls_shootout.c:106-112`) via `mask = 0 - bitXor(shr(bitAnd(g4, U32_MASK), 31), 1)` (line 235), since `g4` lies in `[-2^26, 2^26 - 1]`.
2. **BLAKE3 (`zed/w2_blake3.zed`)**:
   - `b3_g` (line 82): `jcc=0`, calls `util$add32` (6x), `util$rotr32` (4x), `s1_box_alloc` (1x for `G4`).
   - `b3_round` (line 96): 8 `b3_g` + 1 `B3State` `s1_box_alloc` (9 allocs/round); `b3_permute` (line 127): 1 `B3Msg` `s1_box_alloc`; `b3_compress` (line 148): 7 rounds + 6 permutes + 2 internal allocs = **71 `s1_box_alloc` per compression**, 0 hardware `ror`.
   - Note: `w2_blake3` chains single-block `b3_compress` calls (`FLAGS_SINGLE_ROOT = 11`, line 79) rather than building a multi-chunk Merkle tree.
3. **X25519 (`zed/w3_x25519.zed`, `zed/fe25519.zed`)**:
   - `w3__x25519$scalar_bit` (`w3_x25519.zed:11`, 110 insns): emits **`jcc=7`** (`jne` chain at offsets `0x10570..0x105ff`) to select one of 8 scalar words by `pos >> 5`. Although `pos` is a public loop counter (`254..0`), an explicit `match` inside `@cryptosafe` emits 7 branches and 8 `s1_rc_drop` calls per ladder bit (255x per scalar mult).
   - `fe25519$fe_mul_lo` / `fe_mul_hi` (`fe25519.zed:111,181`): `jcc=0`, **123 `s1_int_mul_slow`** + **90 `s1_int_add_slow`** per `fe_mul`.

---

### 3.4 `AES-256-GCM` Audit (Inventory Gap in `zed-benchmarks` + `zedc/benchmarks/c_vs_zed/systems/aes_gcm`)

- **Inventory gap**: `ZedPL/zed-benchmarks` contains **zero** AES benchmarks. The only AES-GCM C-vs-Zed benchmark in the ZedPL ecosystem is `ZedPL/zedc/benchmarks/c_vs_zed/systems/aes_gcm.{c,zed}` (`379` LOC C99, `497` LOC Zed).
- **`s1_v25` build**: `functions=33 structs=0 consts=17 blocks=340 insts=2493 cryptosafe=0 main=true`; object size `455,000` bytes.
- **C99 baseline check (`scale=1`)**: `bench=aes_gcm buf_bytes=32768 nist_tc16=PASS roundtrip=PASS tag=8b9452850015da20c7e58ad47dadcf7a fnv1a64=4bb9e5f51c819c3a`.

#### Constant-Time IR & Parity Findings
1. **Zero `@cryptosafe` coverage (`cryptosafe=0`)**:
   - `aes_gcm.zed:41-80` (`xtime`, `gf256_mul`, `gf256_inv`, `rotl8`, `sbox_byte`), `aes_gcm.zed:181-229` (`gf128_mul_word`, `gf128_mul`), `aes_gcm.zed:232-315` (`ghash_bytes`, `aes256_gcm_crypt`), and `aes_gcm.zed:389-399` (`ct_bytes_eq`) are **not** annotated `@cryptosafe`.
   - Consequence: `s1_v25` omits stack/register epilogue scrubbing and runs non-CT optimization passes over AES round keys, S-box intermediates, and GHASH subkey `H`.
2. **Strong algorithmic constant-time design (table-free GF($2^8$) + GF($2^{128}$))**:
   - Both `aes_gcm.c:41-64` and `aes_gcm.zed:41-80` compute the AES S-box algebraically via 11-mul GF($2^8$) inversion ($x^{254}$) + affine transform — **zero S-box LUTs**, eliminating cache-timing attacks.
   - Both `aes_gcm.c` and `aes_gcm.zed:181-229` compute GHASH via 128-step bit-serial GF($2^{128}$) multiplication with no secret-indexed lookup tables, and `aes_gcm.zed:389-399` (`ct_bytes_eq`) uses full-length XOR-OR accumulation.
   - **Minor portability note**: `aes_gcm.zed:50` (`bitAnd(b, 1) * a`), `aes_gcm.zed:204-207` (`bit * v0..v3`), and `aes_gcm.zed:212` (`lsb * GHASH_R`) use integer multiplication as a 0/1 mask. Replacing `bit * x` with bitwise mask `bitAnd(0 - bit, x)` avoids DOIT `mul` gating (`#ditRequired` in `cryptosafe_doit.zed:8-10`) on non-DOIT CPUs.
3. **Branch on `is_enc` / `do_mix` / `rem` (public controls)**:
   - `aes_gcm.zed:123` (`do_mix`), `140,143` (`rem == 0`, `rem == 4` in key schedule), `271,273` (word/byte index), `312` (`is_enc`) depend only on public round indices or mode flags.

---

### 3.5 `Merkle Trees` Audit (Inventory Gap in `zed-benchmarks` + `zedc` `sha256_merkle` & `crypto_blake3_merkle`)

- **Inventory gap**: `ZedPL/zed-benchmarks` has only the streaming BLAKE3 Merkle CV stack inside `benchmarks/crypto_sha256_blake3/zed/main.zed:187-233` (`b3_hash`). Standalone SHA-256 Merkle and multi-message BLAKE3 Merkle benchmarks exist only in `ZedPL/zedc/benchmarks/c_vs_zed/`:
  - `sha256_merkle/sha256_merkle.{c,zed}` (`310` LOC C99, `854` LOC Zed): `s1_v25 check` PASS (`functions=24 structs=1 consts=228 blocks=167 insts=2942 cryptosafe=0 main=true`), `emit-obj` PASS (`194,560` B). C baseline (`scale=1`): `root=0f020f43fcd2180f80e129a62d9be9b1715b371acc926d11ee54de65f669f9b6 verified_proofs=256 fnv64=88e23e9a937804c1`.
  - `crypto_blake3_merkle/crypto_blake3_merkle.{c,zed}` (`441` LOC C99, `1530` LOC Zed): `s1_v25 check` PASS (`functions=36 structs=2 consts=59 blocks=573 insts=7362 cryptosafe=0 main=true`), `emit-obj` PASS (`387,360` B). C baseline (`scale=1`): `msgs=64 chunks=5214 leaf_blocks=82938 parent_merges=5213 bytes=5306016 kat_ok=3 ok=1 super_root=9ee1dd7d50c2498440ca1c0606d176112584ed535aa68eb8b2581f432d760a2b fnv64=449d7d17098c7665`.

#### Findings
1. **Zero `@cryptosafe` annotations (`cryptosafe=0`)** across `b3_hash` (`zed-benchmarks/benchmarks/crypto_sha256_blake3/zed/main.zed:187`), `sha256_merkle.zed`, and `crypto_blake3_merkle.zed`.
2. **Hygiene LOC violations in `zedc` Merkle benchmarks**: `sha256_merkle.zed` (`854` LOC) and `crypto_blake3_merkle.zed` (`1,530` LOC) both exceed the `<= 500` LOC per-file standard.

---

## 4. Prioritized Remediation Roadmap

1. **P0 — Compiler (`zedc`)**: Introduce a **constant-time-safe optimization tier** for `@cryptosafe` functions that enables:
   - Unboxed fixed-width `i64`/`u32` lowering (`ir_opt_bigint_elim_bit64` + `ir_opt_bigint_elim_param_seed` for closed `int[0..=0xFFFF_FFFF]` / `int[0..=2^56-1]` ranges) so `@cryptosafe` arithmetic emits native DOIT-safe x86-64 ALU instructions instead of variable-time `s1_int_*_slow` calls.
   - Constant-time-preserving inlining + SROA for `@cryptosafe` leaf helpers returning structs/tuples (`chacha_qr`, `b3_g`, `cc_qr`, `rotr32`, `rotl32`, `add32`, `ct_select`), eliminating 56–91 `s1_box_alloc` calls per block and closing the un-zeroed slab-memory leak on `s1_rc_drop`.
   - Hardware `rol`/`ror` pattern recognition (`ir_opt_v9_bitwise_idioms` for constant-shift `bitOr(shl(x, k), shr(x, 32-k))`) inside `@cryptosafe` (immediate-count `rol`/`ror` is DOIT-safe per `cryptosafe_doit.zed:49`).
2. **P0 — Verifier (`zedc`)**: Escalate `W_CRYPTOSAFE_BARE` (`ir_validate.zed:418`) or add `#secret` taint annotations to key/state/message parameters in all `zed-benchmarks` `@cryptosafe` functions, and reject `s1_int_div_slow`/`s1_int_mod_slow` inside `@cryptosafe` unconditionally (fixing `b3_chunk_cv`'s `div BLOCK_LEN` at `crypto_sha256_blake3/zed/main.zed:159` -> `shr(clen + 63, 6)`).
3. **P1 — Benchmarks (`zed-benchmarks`)**:
   - Port `aes_gcm` and `sha256_merkle` from `zedc/benchmarks/c_vs_zed/` into `ZedPL/zed-benchmarks` (split to `<= 500` LOC/file, add `@cryptosafe` + `#secret` annotations, replace `bit * x` with `bitAnd(0 - bit, x)` in `aes_gcm`).
   - Fix `crypto_sha256_blake3/zed/sha256.zed:151-185`: bind `SHA256_K` once before the loop (eliminating 128 cache lookups/block) and guard schedule expansion or unroll cleanly to avoid 16 wasted rounds (`r = 48..63`).
   - Fix CLI negative-integer parsing (`parse_nonneg_int`) and vector-failure exit code parity across `crypto_sha256_blake3` and `cryptosafe_chacha20`.
