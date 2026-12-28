# `libzed` v0.9.1 Security Audit: `src/crypto/` & `src/random/` (`@cryptosafe(#secret)`, Constant-Time Discipline & `s1_v25 check`)

- **Audit ID:** `w223_03_libzed_audit_crypto_cryptosafe`
- **Audited Repository:** `ZedPL/libzed` @ `406dda9` (`origin/main`)
- **Compiler Baseline:** `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`) against `ZedPL/zedc` @ `4f191944`
- **Scope:** All 15 `.zed` files under `libzed/src/crypto/` (6 production modules, 4 test suites) and `libzed/src/random/` (4 production modules, 1 test suite), plus auxiliary check of `libzed/tests/crypto_ct_test.zed`.

---

## 1. Executive Summary

| Metric | Result | Notes |
| --- | --- | --- |
| `s1_v25 check` (in-scope files) | **15 / 15 PASS, 0 FAIL** | 0 errors; 6 `W_UNCALLED_TEST_FN` warnings across 4 `src/crypto/tests/*.zed` files |
| `s1_v25 check` (auxiliary `tests/crypto_ct_test.zed`) | **1 / 1 PASS, 0 FAIL** | 8 `W_UNCALLED_TEST_FN` warnings |
| `s1_v25 fmt --check` (in-scope files) | **13 / 15 PASS, 2 FAIL** | Formatting drift in `src/crypto/tls13_record_fsm.zed` and `src/random/prng.zed` |
| Production functions in `src/crypto/` | **132 total** | **0** `@cryptosafe(#secret)`, **112** bare `@cryptosafe`, **20** unannotated |
| Production functions in `src/random/` | **78 total** | **0** `@cryptosafe(#secret)`, **0** bare `@cryptosafe`, **78** unannotated |
| Security / Taint / Constant-Time / RC Findings | **11 concrete findings** | 1 Critical, 4 High, 4 Medium, 2 Low/Info |

**Headline Verdict:** While every file in `src/crypto/` and `src/random/` passes `s1_v25 check` with zero compiler errors and the low-level Curve25519/ChaCha20/Poly1305/BLAKE3 cores follow strong branchless arithmetic, **four critical/high gaps block full `@cryptosafe(#secret)` assurance**:

1. **Zero `@cryptosafe(#secret)` annotations anywhere in `src/random/csprng.zed` (0/14) or `src/random/entropy_monitor.zed` (0/15)** — the ChaCha20 DRBG's fast-key-erasure ratchet (`crypto_next_bytes`), entropy mixer (`drbg_mix_entropy`), and reseed path run outside `@cryptosafe`, and `EntropyMonitor` retains plaintext raw entropy bytes (`rct_last`, `apt_anchor`) inside `CryptoRandom.monitor` indefinitely.
2. **Systemic omission of explicit `(#secret)` taint label across all of `src/crypto/` (0/112)** — all 112 annotated functions use bare `@cryptosafe` instead of the canonical `@cryptosafe(#secret)` form used by `zedc`'s stdlib (`zed/lib/crypto/*.zed`) and spec (`design/04-type-system-and-verification/04-facets-units-and-security-part2.md` §7).
3. **Secret-dependent early-exit loop in unannotated `strip_inner_padding` (`src/crypto/tls13_record_fsm.zed:199-215`)** called directly on decrypted secret `TLSInnerPlaintext` inside `@cryptosafe` `tls_record_open` (`L246`).
4. **Unannotated secret-touching SHA-256 & byte-slice helpers in `src/crypto/tls13_key_schedule.zed:111-193`** (`sha256_schedule`, `sha256_pad`, `rotr32`, `u32`, `get_i`, `tls_concat_bytes`, `tls_slice_bytes`, `tls_zero_bytes`) invoked directly from `@cryptosafe` `sha256_compress`, `sha256_bytes`, `hmac_sha256`, and `hkdf_expand_raw`.

---

## 2. Exact `s1_v25 check` & `s1_v25 fmt --check` Inventory

Note: `s1_v25 check` reports transitive workspace totals (including imported modules). For example, `src/random/csprng.zed` reports `cryptosafe=22` solely because it imports `chacha20_block` from `src/crypto/aead_chacha_poly.zed` (which contributes all 22 `@cryptosafe` functions); `csprng.zed` itself defines **0** `@cryptosafe` functions.

| File | `s1_v25 check` | `functions` | `structs` | `consts` | `blocks` | `insts` | `cryptosafe` (transitive) | Warnings | `fmt --check` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `src/crypto/aead_chacha_poly.zed` | PASS | 22 | 1 | 6 | 79 | 1121 | 22 | 0 | PASS |
| `src/crypto/hkdf_blake3.zed` | PASS | 57 | 3 | 40 | 260 | 2997 | 54 | 0 | PASS |
| `src/crypto/tls13_key_schedule.zed` | PASS | 28 | 2 | 78 | 142 | 1775 | 15 | 0 | PASS |
| `src/crypto/tls13_record_fsm.zed` | PASS | 49 | 5 | 105 | 262 | 2931 | 25 | 0 | **FAIL** |
| `src/crypto/x25519_ed25519.zed` | PASS | 102 | 5 | 72 | 460 | 5780 | 87 | 0 | PASS |
| `src/crypto/x25519_fe.zed` | PASS | 47 | 2 | 6 | 129 | 2548 | 39 | 0 | PASS |
| `src/crypto/tests/crypto_aead_tests.zed` | PASS | 24 | 1 | 6 | 209 | 1793 | 22 | 1 (`W_UNCALLED_TEST_FN`) | PASS |
| `src/crypto/tests/crypto_hkdf_blake3_tests.zed` | PASS | 59 | 3 | 40 | 368 | 3614 | 54 | 1 (`W_UNCALLED_TEST_FN`) | PASS |
| `src/crypto/tests/crypto_tls13_tests.zed` | PASS | 52 | 5 | 105 | 608 | 4904 | 25 | 2 (`W_UNCALLED_TEST_FN`) | PASS |
| `src/crypto/tests/crypto_x25519_ed25519_tests.zed` | PASS | 106 | 5 | 72 | 663 | 6775 | 87 | 2 (`W_UNCALLED_TEST_FN`) | PASS |
| `src/random/csprng.zed` | PASS | 129 | 8 | 56 | 970 | 7477 | 22 | 0 | PASS |
| `src/random/entropy_monitor.zed` | PASS | 16 | 2 | 11 | 94 | 635 | 0 | 0 | PASS |
| `src/random/prng.zed` | PASS | 76 | 4 | 34 | 660 | 4910 | 0 | 0 | **FAIL** |
| `src/random/random.zed` | PASS | 573 | 34 | 210 | 4155 | 23728 | 22 | 0 | PASS |
| `src/random/tests/random_tests.zed` | PASS | 581 | 34 | 210 | 4706 | 26065 | 22 | 0 | PASS |
| **In-Scope Total (15 files)** | **15 PASS / 0 FAIL** | — | — | — | — | — | — | **6 warnings** | **13 PASS / 2 FAIL** |
| *Auxiliary:* `tests/crypto_ct_test.zed` | PASS | 119 | 5 | 72 | 751 | 7100 | 87 | 8 (`W_UNCALLED_TEST_FN`) | n/a |

---

## 3. Per-Module `@cryptosafe(#secret)` Coverage Matrix (Local Definitions)

| Module | Lines | Total Fns | `@cryptosafe(#secret)` | Bare `@cryptosafe` | Unannotated | Coverage Assessment |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `src/crypto/aead_chacha_poly.zed` | 380 | 22 | 0 | 22 | 0 | 100% bare `@cryptosafe`; needs `(#secret)` + branchless `hex_nib` |
| `src/crypto/hkdf_blake3.zed` | 499 | 32 | 0 | 32 | 0 | 100% bare `@cryptosafe`; misplaced `@cryptosafe` on `local PERM` (`L109`) |
| `src/crypto/x25519_fe.zed` | 432 | 17 | 0 | 17 | 0 | 100% bare `@cryptosafe`; clean straight-line Ref10 field ops |
| `src/crypto/x25519_ed25519.zed` | 435 | 19 | 0 | 16 | 3 | Secret signing/DH 100% bare `@cryptosafe`; 3 public verify fns unannotated |
| `src/crypto/tls13_key_schedule.zed` | 432 | 24 | 0 | 15 | 9 | **Gap:** 8 secret-touching SHA-256/byte helpers unannotated (`L111-193`) |
| `src/crypto/tls13_record_fsm.zed` | 336 | 18 | 0 | 10 | 8 | **Gap:** `strip_inner_padding` (`L199`), `be32_bytes` (`L78`), state constructors unannotated |
| `src/random/csprng.zed` | 227 | 14 | 0 | 0 | 14 | **Critical Gap:** 0% coverage on ChaCha20 DRBG key mixing & ratcheting |
| `src/random/entropy_monitor.zed` | 238 | 15 | 0 | 0 | 15 | **High Gap:** 0% coverage on raw OS entropy byte ingestion & state |
| `src/random/prng.zed` | 277 | 17 | 0 | 0 | 17 | Intentional (non-cryptographic `#seededPrng` SplitMix64/Xoshiro256++) |
| `src/random/random.zed` | 176 | 32 | 0 | 0 | 32 | **Gap:** 9 CSPRNG facade wrappers (`L139-171`) unannotated |

---

## 4. Concrete Security, Taint, Constant-Time & RC Findings

### F-01 [CRITICAL] — ChaCha20 CSPRNG (`src/random/csprng.zed`) Has Zero `@cryptosafe(#secret)` Coverage, Undermining Fast-Key-Erasure Ratcheting
- **Locations:**
  - `src/random/csprng.zed:54` (`zero_bytes`), `L61` (`get_byte`), `L67` (`slice_bytes`), `L98` (`bytes_to_u64_le`)
  - `src/random/csprng.zed:75-95` (`drbg_mix_entropy`)
  - `src/random/csprng.zed:108` (`drbg_chacha20_block`), `L114-127` (`random_crypto_with_config`), `L131-134` (`random_crypto_from_entropy`)
  - `src/random/csprng.zed:138-151` (`reseed`), `L155-185` (`crypto_next_bytes`), `L189-197` (`crypto_next_u64`)
  - `src/random/random.zed:139-171` (re-exporting facade wrappers)
- **Details:** None of the 14 functions in `csprng.zed` (or its 9 wrappers in `random.zed`) carry `@cryptosafe(#secret)`. In particular:
  - `drbg_mix_entropy` (`L75-95`) XORs secret DRBG keys (`cur_key`) with raw OS `entropy` bytes and slices `(k', nc')` from `blk = chacha20_block(...)` outside any `@cryptosafe` frame.
  - `crypto_next_bytes` (`L155-185`) performs the fast-key-erasure ratchet at `L179-182` (`ratchet = chacha20_block(crng.key, crng.counter + n_blocks, crng.nonce)`), claiming backtracking resistance, yet `ratchet`, `ks`, and the previous `crng.key`/`crng.nonce` frames receive **no `@cryptosafe` epilogue register/stack wipe** and **no DIT activation**.
  - `drbg_mix_entropy` (`L78`) and `crypto_next_bytes` (`L165`) also use hardware integer division `div` (`(entropy.len + key_len - 1) div key_len`, `(n + blk_sz - 1) div blk_sz`) instead of constant-time bit shifts (`shr(..., 5)` / `shr(..., 6)`).
- **Remediation:** Annotate all secret-handling CSPRNG functions in `src/random/csprng.zed` and their `src/random/random.zed` wrappers with `@cryptosafe(#secret)`; replace `div 32` / `div 64` with `shr(..., 5)` / `shr(..., 6)`; explicitly zeroize `ratchet`, `mixed_k`, and consumed `crng.key`/`crng.nonce` buffers once superseded.

### F-02 [HIGH] — Secret-Dependent Early-Exit Loop & Missing `@cryptosafe(#secret)` in `strip_inner_padding`
- **Locations:** `src/crypto/tls13_record_fsm.zed:199-215` (`strip_inner_padding`), called from `@cryptosafe` `tls_record_open` at `src/crypto/tls13_record_fsm.zed:246`.
- **Details:** After `tls_record_open` decrypts `inner = aead_ctr_xor(st.keys.key, nonce, ct)` (`L245`), it immediately invokes `strip_inner_padding(inner)` (`L246`), which:
  1. Lacks `@cryptosafe(#secret)` despite operating directly on decrypted secret `TLSInnerPlaintext`.
  2. Uses an early-exit loop (`while i >= 0 && pos < 0` at `L203`, branching on `if rec_b(inner, i) != 0` at `L204`) that terminates as soon as the first non-zero trailing byte is found, leaking the exact RFC 8446 §5.4 padding length (and thus unpadded plaintext length) through execution timing.
- **Remediation:** Annotate `strip_inner_padding` with `@cryptosafe(#secret)` and rewrite the scan to iterate unconditionally over the entire `inner` buffer using constant-time masks (`ct_select`) to capture the highest non-zero index without early exit.

### F-03 [HIGH] — Plaintext Raw Entropy Bytes Persisted in `CryptoRandom.monitor` & Non-Constant-Time Entropy Ingestion
- **Locations:**
  - `src/random/entropy_monitor.zed:54` (`rct_last: int[0..=255]`), `L57` (`apt_anchor: int[0..=255]`)
  - `src/random/entropy_monitor.zed:148-179` (`monitor_ingest_byte`), `L182-199` (`monitor_ingest_bytes`)
  - `src/random/csprng.zed:42` (`CryptoRandom.monitor: EntropyMonitor`)
- **Details:**
  1. `EntropyMonitor` stores raw OS entropy bytes directly in `rct_last` (`L54`) and `apt_anchor` (`L57`), and `CryptoRandom` embeds `monitor: EntropyMonitor` (`csprng.zed:42`). Even after `drbg_mix_entropy` and fast-key-erasure ratcheting, plaintext raw seed bytes remain live in memory inside `CryptoRandom.monitor` for the lifetime of the DRBG.
  2. All 15 functions in `entropy_monitor.zed` lack `@cryptosafe(#secret)`. `monitor_ingest_byte` (`L152-164`) branches directly on raw entropy byte equality (`b == m.rct_last`, `b == m.apt_anchor`), and `monitor_ingest_bytes` (`L187`) short-circuits (`while i < samples.len && !failed`) on health failure.
- **Remediation:** Annotate `monitor_ingest_byte`, `monitor_ingest_bytes`, `monitor_reseed`, and `normalize_byte` with `@cryptosafe(#secret)`; use branchless comparisons (`ct_select`) for RCT/APT updates; consider zeroizing or blinding `rct_last`/`apt_anchor` (or hashing/separating monitor state) once a seed/reseed batch completes if continuous cross-reseed raw byte retention is not required.

### F-04 [HIGH] — Unannotated Secret-Touching Helpers Called Inside `@cryptosafe` TLS 1.3 Key Schedule & SHA-256
- **Locations:** `src/crypto/tls13_key_schedule.zed`:
  - `L111` (`get_i`), `L114` (`u32`), `L117` (`rotr32`)
  - `L120` (`tls_zero_bytes`), `L129` (`tls_concat_bytes`), `L138` (`tls_slice_bytes`)
  - `L147` (`sha256_pad`), `L167` (`sha256_schedule`)
- **Details:** All 8 helpers are invoked directly from `@cryptosafe` functions (`sha256_compress` at `L198, L210, L215`; `sha256_bytes` at `L243, L256`; `hmac_sha256` at `L293, L298, L305, L308-309`; `hkdf_expand_raw` at `L328, L330, L333`) on secret keys (`early_secret`, `handshake_secret`, `master_secret`, `ipad`, `opad`, `prk`). Most critically, `sha256_schedule` (`L167-193`) expands 64-byte secret HMAC key-pad blocks into 64 schedule words `W[0..63]` inside a non-`@cryptosafe` function frame, so registers/stack slots holding the expanded HMAC key schedule are not guaranteed to be wiped on return.
- **Remediation:** Annotate all 8 functions with `@cryptosafe(#secret)`. Additionally, replace `(out_len + 31) div 32` at `src/crypto/tls13_key_schedule.zed:322` with `shr(out_len + 31, 5)` to eliminate variable-time hardware division inside `@cryptosafe` `hkdf_expand_raw`.

### F-05 [HIGH] — Heap-Allocated `[int]` Secret Slices Lack Explicit Wipe Before Perceus RC Reallocation / Drop
- **Locations:** Across `src/crypto/aead_chacha_poly.zed` (`L104, L141, L325`), `src/crypto/hkdf_blake3.zed` (`L71, L124, L299, L471`), `src/crypto/tls13_key_schedule.zed` (`L293-309`), `src/crypto/x25519_ed25519.zed` (`L102, L360, L377-399`), and `src/random/csprng.zed` (`L84, L166, L179-182`).
- **Details:** Secret keys, Poly1305 one-time keys (`otk`, `blk0`), HMAC `ipad`/`opad`, Ed25519 private scalars (`e0`, `a`, `r_sc`), and CSPRNG keys/ratchet blocks are stored in dynamically grown `[int]` heap slices (`acc' = acc.push(...)`). Geometric reallocations copy secret bytes into new allocations and release prior buffers via Perceus RC decrement; outside `@cryptosafe` (notably `csprng.zed` and `tls13_key_schedule.zed` helpers) — and wherever heap buffers are freed without explicit zeroing — secret material can linger in slab/allocator free-lists.
- **Remediation:** Pair `@cryptosafe(#secret)` coverage with explicit wipe-before-drop helpers for sensitive intermediate buffers (especially `otk`, `blk0`, `ipad`, `opad`, `e0`, `a`, `r_sc`, `crng.key`, `ratchet`) and verify under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` and `--valgrind-slab`.

### F-06 [MEDIUM] — Systemic Omission of Explicit `(#secret)` Label on All `@cryptosafe` Annotations + Misplaced Annotation on Constant `PERM`
- **Locations:**
  - All 112 `@cryptosafe` annotations across `src/crypto/aead_chacha_poly.zed` (22), `src/crypto/hkdf_blake3.zed` (32), `src/crypto/x25519_fe.zed` (17), `src/crypto/x25519_ed25519.zed` (16), `src/crypto/tls13_key_schedule.zed` (15), and `src/crypto/tls13_record_fsm.zed` (10).
  - `src/crypto/hkdf_blake3.zed:109-110`: `@cryptosafe` placed on `local PERM = [2, 6, 3, ...]` (a public constant array, not a function).
- **Details:** While `s1_v25` currently accepts bare `@cryptosafe` (`zed/selfhost/check/taint/transfer_a.zed:262` checks `nm == "cryptosafe"`), the language spec (`design/04-type-system-and-verification/04-facets-units-and-security-part2.md` §7) and `zedc`'s stdlib (`zed/lib/crypto/*.zed`) use `@cryptosafe(#secret)` to bind the `#secret` taint lattice label explicitly. As taint-label enforcement tightens, bare `@cryptosafe` risks diverging from `#secret`-scoped verification.
- **Remediation:** Upgrade all 112 bare `@cryptosafe` annotations in `src/crypto/` to `@cryptosafe(#secret)` and remove the misplaced `@cryptosafe` from `local PERM` at `src/crypto/hkdf_blake3.zed:109`.

### F-07 [MEDIUM] — Data-Dependent Branches in `@cryptosafe` `hex_nib` & Missing 32-Bit Counter Overflow Guard in `chacha20_xor`
- **Locations:**
  - `src/crypto/aead_chacha_poly.zed:362-365` (`hex_nib`) and `L368-380` (`hex_to_bytes`)
  - `src/crypto/aead_chacha_poly.zed:149-164` (`chacha20_xor`) and `L336-359` (`aead_chacha20_poly1305_seal` / `open`)
  - `src/crypto/aead_chacha_poly.zed:103-145` (`chacha20_block`), `L278-300` (`poly1305_mac`)
- **Details:**
  1. `hex_nib(c: int)` (`L363-365`) is annotated `@cryptosafe` and exported via `hex_to_bytes`, yet branches on character ranges (`if c >= 48 && c <= 57 ... else if c >= 97 && c <= 102 ... else if c >= 65 && c <= 70`). If any caller decodes a hex-encoded secret key with `hex_to_bytes`, nibble values leak via branch timing.
  2. `chacha20_xor` (`L154`) wraps `add32(counter, blk)` modulo `2^32` without guarding against counter wrap-around into block `0` (which holds the Poly1305 one-time key in AEAD mode; RFC 8439 §2.4 caps messages at `(2^32 - 1) * 64` bytes).
  3. Exported `chacha20_block` (`L103`) and `poly1305_mac` (`L278`) do not reject short/oversized `key`/`nonce`/`otk` slices (silently zero-padding via `gb` or truncating trailing bytes).
- **Remediation:** Implement `hex_nib` branchlessly with bitwise range masks (or unannotate and rename to `public_hex_to_bytes`); reject `counter + n_blocks > 0xFFFFFFFF` in `chacha20_xor` / AEAD `seal` & `open`; validate `key.len == 32`, `nonce.len == 12`, and `otk.len == 32` at public entrypoints.

### F-08 [MEDIUM] — Custom `HMAC-SHA256-CTR` AEAD & Defensive `@sentinel []` Collapse in `src/crypto/tls13_record_fsm.zed`
- **Locations:**
  - `src/crypto/tls13_record_fsm.zed:78-83` (`be32_bytes` — unannotated helper called from `@cryptosafe` `aead_ctr_xor` at `L131` and `aead_tag` at `L156`)
  - `src/crypto/tls13_record_fsm.zed:126-159` (`aead_ctr_xor`, `aead_tag`)
  - `src/crypto/tls13_record_fsm.zed:162` (`tls_record_state_new`), `L257` (`tls_fsm_new`) — unannotated constructors handling secret `TlsTrafficKeys` / `TlsKeySchedule`
  - `src/crypto/tls13_record_fsm.zed:325-327` (`tls_fsm_on_server_finished`)
- **Details:**
  1. `tls13_record_fsm.zed` uses a bespoke `HMAC-SHA256-CTR` + truncated-HMAC Encrypt-then-MAC scheme (`L126-159`) rather than RFC 8446 §5.2's standard `TLS_CHACHA20_POLY1305_SHA256` (even though `src/crypto/aead_chacha_poly.zed` is already present in the same directory).
  2. At `L325-327`, `tls_fsm_on_server_finished` collapses `#invalidLength` from `tls_finished_verify_data` into `@sentinel []` before calling `ct_bytes_eq(verify_data, expected)`. Although `pre_hash = sha256_bytes(...)` is always 32 bytes today (making `#invalidLength` unreachable), collapsing an error to `[]` before equality comparison is a brittle fail-open pattern (an empty `verify_data` would match `@sentinel []`).
- **Remediation:** Annotate `be32_bytes`, `tls_record_state_new`, and `tls_fsm_new` with `@cryptosafe(#secret)`; propagate `#invalidLength` via `match` in `tls_fsm_on_server_finished` instead of `@sentinel []`; wire `aead_chacha20_poly1305_seal` / `open` for RFC 8446 wire interoperability.

### F-09 [MEDIUM] — Public-Key Verification Assumptions & Cofactorless Ed25519 Verification in `src/crypto/x25519_ed25519.zed`
- **Locations:** `src/crypto/x25519_ed25519.zed:224-237` (`ed_mul_pub`), `L250-274` (`ed_unpack`), `L404-435` (`ed25519_verify`).
- **Details:** `ed_mul_pub` (`L235`, branching on `bit == 1`), `ed_unpack` (`L255, L265-269`), and `ed25519_verify` (`L414`, early-exit `while step < 32 && res == 0`) are intentionally unannotated because Ed25519 verification takes public inputs. Additionally, `L427-429` checks `S*B == R + k*A` (cofactorless) without rejecting small-order `pub_key` or `R` points (whereas strict consensus profiles like ZIP-215 / RFC 8032 §5.1.7 cofactored `8*S*B == 8*R + 8*k*A` differ on torsion components).
- **Remediation:** Document explicitly on `ed25519_verify` that inputs are treated as public and that verification uses cofactorless equation `S*B == R + k*A` (or add an opt-in strict small-order check / cofactored check).

### F-10 [LOW] — Repeated Per-Call Hex Decoding of SHA-512 Constants in `src/crypto/hkdf_blake3.zed`
- **Locations:** `src/crypto/hkdf_blake3.zed:471-472` (`kb = hex_to_bytes(K_HEX); hb = hex_to_bytes(H0_HEX);`).
- **Details:** Every call to `sha512()` re-decodes 704 bytes of hex constants (`K_HEX` + `H0_HEX`) into fresh heap `[int]` slices via `hex_to_bytes`, causing unnecessary Perceus RC allocation churn (and transitively calling branching `hex_nib` on public constants inside `@cryptosafe` `sha512`).
- **Remediation:** Pre-store `K_HI`/`K_LO` and `H0_HI`/`H0_LO` as module-level `[int]` constant arrays (matching `SHA256_K` and `SHA256_IV` in `tls13_key_schedule.zed:23-91`).

### F-11 [LOW] — `W_UNCALLED_TEST_FN` Compiler Warnings & `s1_v25 fmt --check` Drift
- **Locations:**
  - `W_UNCALLED_TEST_FN` (6 warnings): `src/crypto/tests/crypto_aead_tests.zed:22`, `crypto_hkdf_blake3_tests.zed:21`, `crypto_tls13_tests.zed:46,110`, `crypto_x25519_ed25519_tests.zed:27,44` (plus 8 in auxiliary `tests/crypto_ct_test.zed`).
  - `s1_v25 fmt --check` failures (2 files): `src/crypto/tls13_record_fsm.zed`, `src/random/prng.zed`.
- **Remediation:** Wrap `src/crypto/tests/*.zed` entrypoints in `test { ... -> true }` blocks (matching `src/random/tests/random_tests.zed`) and run `s1_v25 fmt` on `src/crypto/tls13_record_fsm.zed` and `src/random/prng.zed`.

---

## 5. Positive Security & RC Hygiene Observations

- **Constant-time Curve25519 / X25519 / Ed25519 signing core:** `src/crypto/x25519_fe.zed` implements completely branchless, loop-free Ref10 10-limb arithmetic (`fe_add`, `fe_sub`, `fe_sel`, `fe_carry`, `fe_mul`, `fe_inv`, `fe_pack`), `x25519_scalarmult` (`x25519_ed25519.zed:100-142`) runs a fixed 255-step branchless Montgomery ladder with fail-closed `#lowOrderPoint` rejection via `ct_zero32`, and `ed25519_sign` (`L375-401`) uses constant-time `ed_mul` and constant-time Barrett-style `sc_mod_l` (`L278-356`).
- **Constant-time ChaCha20 & Poly1305 core:** `src/crypto/aead_chacha_poly.zed` implements branchless radix-$2^{26}$ Poly1305 reduction (`poly_finish` `L222-274` using `ct_select`), full-length constant-time `ct_bytes_eq` (`L73-82`), and fail-closed `aead_chacha20_poly1305_open` (`L348-359`) that verifies the tag before decrypting.
- **Perceus `RC == 1` in-place update discipline:** `sw` helpers (`aead_chacha_poly.zed:31`, `hkdf_blake3.zed:43`, `x25519_ed25519.zed:78`, `prng.zed:241`) use `ws.set(idx, v) else #outOfBounds -> @sentinel []`, avoiding fallback aliasing of `ws` so Perceus mutates state arrays in place at `RC == 1`.
- **Fail-closed PRNG/CSPRNG type separation:** `src/random/csprng.zed` statically tags `Random` (`mode: #seededPrng`) vs `CryptoRandom` (`mode: #cryptoCsprng`) and rejects any seeded PRNG passed to `reseed`, `crypto_next_bytes`, `crypto_next_u64`, `crypto_health`, or `crypto_bytes_remaining` with `#nonCryptoRng`.

---

## 6. Prioritized Remediation Roadmap

1. **P0 (Critical):** Add `@cryptosafe(#secret)` to `src/random/csprng.zed` (all secret-handling functions) and its `src/random/random.zed` facade wrappers; wipe superseded `key`, `nonce`, and `ratchet` buffers on ratchet/reseed; replace `div` with shifts.
2. **P1 (High):** Annotate `strip_inner_padding` (`src/crypto/tls13_record_fsm.zed:199`) with `@cryptosafe(#secret)` and replace its early-exit scan with a full-buffer branchless `ct_select` scan.
3. **P1 (High):** Annotate all 8 secret-touching helpers in `src/crypto/tls13_key_schedule.zed:111-193` (especially `sha256_schedule`, `sha256_pad`, `rotr32`) and `be32_bytes` (`tls13_record_fsm.zed:78`) with `@cryptosafe(#secret)`.
4. **P1 (High):** Add `@cryptosafe(#secret)` and branchless RCT/APT updates to `src/random/entropy_monitor.zed`, and eliminate persistent plaintext retention of raw entropy bytes (`rct_last`, `apt_anchor`) inside `CryptoRandom.monitor`.
5. **P2 (Medium):** Upgrade all 112 bare `@cryptosafe` annotations in `src/crypto/` to `@cryptosafe(#secret)`, remove `@cryptosafe` from `local PERM` (`hkdf_blake3.zed:109`), make `hex_nib` branchless (or public-only), guard 32-bit block counter overflow in `chacha20_xor`, and remove `@sentinel []` error collapse in `tls_fsm_on_server_finished`.
6. **P3 (Low):** Pre-encode SHA-512 constants as `[int]` arrays in `hkdf_blake3.zed`, wrap `src/crypto/tests/*.zed` in `test { ... -> true }` blocks to clear all `W_UNCALLED_TEST_FN` warnings, and run `s1_v25 fmt` on `tls13_record_fsm.zed` and `prng.zed`.
