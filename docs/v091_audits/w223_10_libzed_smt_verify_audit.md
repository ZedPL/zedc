# v0.9.1 Audit: `libzed` SMT, Fuzz-SMT, TLA Model Checker, and Cert Oracle (`w223_10`)

- **Audit Scope**: `libzed` packages `src/smt/`, `src/fuzz_smt/`, `src/tla_model/`, `src/cert_oracle/` (commit `6ba4047fbce8`)
- **Compiler**: `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **Repository Baseline (`zedc`)**: `e66c5a81214c`
- **Overall `s1_v25 check` Result**: **68 PASS / 0 FAIL (100.0%)**

## 1. Executive Summary & `s1_v25 check` Pass/Fail Matrix

All 68 `.zed` source and test files across the four verification/formal-methods packages pass `s1_v25 check` cleanly with zero syntax, type, or IR-lowering errors, and zero `unsafe`/`extern`/FFI usage. However, manual soundness, security, taint, and Perceus RC inspection identified **7 High/Critical soundness & security findings** and **6 Medium/Low soundness, taint, and RC-reuse findings** that should be addressed before treating these modules as a trusted verification base (TCB).

| Package | Files Checked | `s1_v25 check` PASS | `s1_v25 check` FAIL | Pass Rate | High/Critical Findings | Medium/Low Findings |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/smt/` | 32 | 32 | 0 | 100.0% | 5 | 2 |
| `src/fuzz_smt/` | 22 | 22 | 0 | 100.0% | 1 | 2 |
| `src/tla_model/` | 7 | 7 | 0 | 100.0% | 0 | 2 |
| `src/cert_oracle/` | 7 | 7 | 0 | 100.0% | 1 | 1 |
| **Total** | **68** | **68** | **0** | **100.0%** | **7** | **6 unique (F-10 spans `smt` & `fuzz_smt`)** |

## 2. Detailed `s1_v25 check` Per-File Results

### 2.1 `src/smt/` (32/32 PASS)

| File | Status | Compiler Summary |
| --- | --- | --- |
| `src/smt/cdcl/analyze.zed` | PASS | `ok: functions=156 structs=16 consts=35 blocks=1070 insts=6194 cryptosafe=0 main=false` |
| `src/smt/cdcl/heap.zed` | PASS | `ok: functions=144 structs=15 consts=30 blocks=836 insts=4739 cryptosafe=0 main=false` |
| `src/smt/cdcl/lrat.zed` | PASS | `ok: functions=143 structs=16 consts=26 blocks=941 insts=5101 cryptosafe=0 main=false` |
| `src/smt/cdcl/propagate.zed` | PASS | `ok: functions=143 structs=15 consts=29 blocks=956 insts=5326 cryptosafe=0 main=false` |
| `src/smt/cdcl/solver.zed` | PASS | `ok: functions=177 structs=16 consts=44 blocks=1575 insts=8900 cryptosafe=0 main=false` |
| `src/smt/cdcl/types.zed` | PASS | `ok: functions=134 structs=15 consts=25 blocks=723 insts=4042 cryptosafe=0 main=false` |
| `src/smt/cdcl/vivify.zed` | PASS | `ok: functions=176 structs=16 consts=43 blocks=1539 insts=8834 cryptosafe=0 main=false` |
| `src/smt/cdcl_core.zed` | PASS | `ok: functions=207 structs=19 consts=48 blocks=2076 insts=11880 cryptosafe=0 main=false` |
| `src/smt/core.zed` | PASS | `ok: functions=371 structs=34 consts=62 blocks=3667 insts=21063 cryptosafe=0 main=false` |
| `src/smt/lrat_alethe.zed` | PASS | `ok: functions=203 structs=21 consts=46 blocks=2100 insts=11755 cryptosafe=0 main=false` |
| `src/smt/smt_bench.zed` | PASS | `ok: functions=249 structs=21 consts=51 blocks=2501 insts=14713 cryptosafe=0 main=false` |
| `src/smt/smt_cdcl_core_bench.zed` | PASS | `ok: functions=213 structs=19 consts=48 blocks=2128 insts=12300 cryptosafe=0 main=false` |
| `src/smt/smt_driver.zed` | PASS | `ok: functions=262 structs=24 consts=53 blocks=2684 insts=15981 cryptosafe=0 main=true` |
| `src/smt/smt_lia_driver.zed` | PASS | `ok: functions=250 structs=25 consts=36 blocks=1724 insts=9561 cryptosafe=0 main=true` |
| `src/smt/smt_sat_test.zed` | PASS | `ok: functions=383 structs=34 consts=62 blocks=3906 insts=22729 cryptosafe=0 main=true` |
| `src/smt/smt_theories_test.zed` | PASS | `ok: functions=384 structs=34 consts=62 blocks=3854 insts=23067 cryptosafe=0 main=true` |
| `src/smt/tests.zed` | PASS | `ok: functions=310 structs=31 consts=54 blocks=3581 insts=21730 cryptosafe=0 main=true` |
| `src/smt/tests/abv_fp_tests.zed` | PASS | `ok: functions=290 structs=27 consts=53 blocks=3358 insts=20234 cryptosafe=0 main=false` |
| `src/smt/tests/bench_driver_tests.zed` | PASS | `ok: functions=310 structs=26 consts=62 blocks=3407 insts=20453 cryptosafe=0 main=true` |
| `src/smt/tests/bv_theories_tests.zed` | PASS | `ok: functions=238 structs=20 consts=51 blocks=2518 insts=15649 cryptosafe=0 main=false` |
| `src/smt/tests/cdcl_core_tests.zed` | PASS | `ok: functions=226 structs=19 consts=54 blocks=2839 insts=17380 cryptosafe=0 main=false` |
| `src/smt/tests/lia_bv_lia_tests.zed` | PASS | `ok: functions=399 structs=37 consts=64 blocks=4405 insts=28135 cryptosafe=0 main=true` |
| `src/smt/tests/lrat_alethe_core_tests.zed` | PASS | `ok: functions=395 structs=38 consts=63 blocks=4344 insts=28173 cryptosafe=0 main=false` |
| `src/smt/theories/abv.zed` | PASS | `ok: functions=245 structs=23 consts=51 blocks=2431 insts=14494 cryptosafe=0 main=false` |
| `src/smt/theories/bv_blast.zed` | PASS | `ok: functions=233 structs=20 consts=50 blocks=2230 insts=13214 cryptosafe=0 main=false` |
| `src/smt/theories/bv_gates.zed` | PASS | `ok: functions=152 structs=16 consts=25 blocks=838 insts=5041 cryptosafe=0 main=false` |
| `src/smt/theories/bv_terms.zed` | PASS | `ok: functions=156 structs=18 consts=28 blocks=1001 insts=5709 cryptosafe=0 main=false` |
| `src/smt/theories/lia_farkas.zed` | PASS | `ok: functions=228 structs=24 consts=34 blocks=1470 insts=7980 cryptosafe=0 main=false` |
| `src/smt/theories/lia_simplex.zed` | PASS | `ok: functions=241 structs=25 consts=35 blocks=1693 insts=9280 cryptosafe=0 main=false` |
| `src/smt/theory_abv_fp.zed` | PASS | `ok: functions=286 structs=27 consts=53 blocks=3084 insts=17880 cryptosafe=0 main=false` |
| `src/smt/theory_bv_lia.zed` | PASS | `ok: functions=386 structs=37 consts=63 blocks=4073 insts=23439 cryptosafe=0 main=false` |
| `src/smt/theory_bv_lia_dom.zed` | PASS | `ok: functions=261 structs=22 consts=52 blocks=2829 insts=16729 cryptosafe=0 main=false` |

### 2.2 `src/fuzz_smt/` (22/22 PASS)

| File | Status | Compiler Summary |
| --- | --- | --- |
| `src/fuzz_smt/bench_pmu.zed` | PASS | `ok: functions=181 structs=16 consts=114 blocks=2003 insts=12363 cryptosafe=0 main=false` |
| `src/fuzz_smt/concolic.zed` | PASS | `ok: functions=58 structs=4 consts=16 blocks=869 insts=4361 cryptosafe=0 main=false` |
| `src/fuzz_smt/corpus_shrink.zed` | PASS | `ok: functions=171 structs=16 consts=81 blocks=1930 insts=11723 cryptosafe=0 main=false` |
| `src/fuzz_smt/fuzz_test.zed` | PASS | `ok: functions=188 structs=17 consts=107 blocks=2263 insts=13921 cryptosafe=0 main=false` |
| `src/fuzz_smt/mutator.zed` | PASS | `ok: functions=151 structs=13 consts=64 blocks=1725 insts=10568 cryptosafe=0 main=false` |
| `src/fuzz_smt/parity_driver.zed` | PASS | `ok: functions=442 structs=43 consts=174 blocks=3905 insts=23307 cryptosafe=0 main=true` |
| `src/fuzz_smt/smt_bench_pmu.zed` | PASS | `ok: functions=470 structs=40 consts=112 blocks=5133 insts=29332 cryptosafe=0 main=false` |
| `src/fuzz_smt/smt_bridge.zed` | PASS | `ok: functions=464 structs=40 consts=103 blocks=5087 insts=28883 cryptosafe=0 main=false` |
| `src/fuzz_smt/smt_bridge_lia.zed` | PASS | `ok: functions=319 structs=31 consts=63 blocks=2787 insts=14992 cryptosafe=0 main=false` |
| `src/fuzz_smt/smt_fuzz_test.zed` | PASS | `ok: functions=594 structs=52 consts=211 blocks=6336 insts=38196 cryptosafe=0 main=false` |
| `src/fuzz_smt/taint_infer.zed` | PASS | `ok: functions=68 structs=5 consts=22 blocks=814 insts=4495 cryptosafe=0 main=false` |
| `src/fuzz_smt/tests/fuzz_core_tests.zed` | PASS | `ok: functions=462 structs=43 consts=207 blocks=4351 insts=26857 cryptosafe=0 main=true` |
| `src/fuzz_smt/tests/fuzz_smt_bridge_tests.zed` | PASS | `ok: functions=475 structs=40 consts=112 blocks=5371 insts=31610 cryptosafe=0 main=false` |
| `src/fuzz_smt/tests/unified_corpus_runner_rtg_tests.zed` | PASS | `ok: functions=43 structs=5 consts=1 blocks=1051 insts=5089 cryptosafe=0 main=true` |
| `src/fuzz_smt/tests/zed_fuzz_gen_tests.zed` | PASS | `ok: functions=33 structs=5 consts=25 blocks=654 insts=3832 cryptosafe=0 main=true` |
| `src/fuzz_smt/tests/zed_fuzz_tests.zed` | PASS | `ok: functions=72 structs=10 consts=16 blocks=799 insts=5417 cryptosafe=0 main=true` |
| `src/fuzz_smt/unified_corpus_runner.zed` | PASS | `ok: functions=28 structs=5 consts=1 blocks=643 insts=2796 cryptosafe=0 main=false` |
| `src/fuzz_smt/zed_ast_gen.zed` | PASS | `ok: functions=22 structs=3 consts=7 blocks=135 insts=1776 cryptosafe=0 main=false` |
| `src/fuzz_smt/zed_diff_oracle.zed` | PASS | `ok: functions=30 structs=4 consts=0 blocks=322 insts=1522 cryptosafe=0 main=false` |
| `src/fuzz_smt/zed_fuzz_cli.zed` | PASS | `ok: functions=62 structs=10 consts=9 blocks=584 insts=4219 cryptosafe=0 main=true` |
| `src/fuzz_smt/zed_fuzz_gen.zed` | PASS | `ok: functions=26 structs=5 consts=13 blocks=360 insts=2553 cryptosafe=0 main=false` |
| `src/fuzz_smt/zed_prog_shrink.zed` | PASS | `ok: functions=17 structs=2 consts=0 blocks=180 insts=856 cryptosafe=0 main=false` |

### 2.3 `src/tla_model/` (7/7 PASS)

| File | Status | Compiler Summary |
| --- | --- | --- |
| `src/tla_model/bench_pmu.zed` | PASS | `ok: functions=285 structs=21 consts=156 blocks=2787 insts=15050 cryptosafe=0 main=true` |
| `src/tla_model/checker.zed` | PASS | `ok: functions=20 structs=7 consts=8 blocks=194 insts=1298 cryptosafe=0 main=false` |
| `src/tla_model/heap_iter_drop.zed` | PASS | `ok: functions=50 structs=9 consts=49 blocks=399 insts=2740 cryptosafe=0 main=false` |
| `src/tla_model/parity_driver.zed` | PASS | `ok: functions=88 structs=11 consts=97 blocks=675 insts=4563 cryptosafe=0 main=true` |
| `src/tla_model/pool_cancel.zed` | PASS | `ok: functions=49 structs=9 consts=49 blocks=422 insts=2802 cryptosafe=0 main=false` |
| `src/tla_model/tests/tla_negative_controls_tests.zed` | PASS | `ok: functions=29 structs=7 consts=8 blocks=271 insts=1689 cryptosafe=0 main=false` |
| `src/tla_model/tla_test.zed` | PASS | `ok: functions=311 structs=21 consts=212 blocks=3341 insts=17954 cryptosafe=0 main=false` |

### 2.4 `src/cert_oracle/` (7/7 PASS)

| File | Status | Compiler Summary |
| --- | --- | --- |
| `src/cert_oracle/bench_pmu.zed` | PASS | `ok: functions=248 structs=24 consts=73 blocks=2821 insts=14419 cryptosafe=0 main=false` |
| `src/cert_oracle/binary_replayer.zed` | PASS | `ok: functions=15 structs=4 consts=20 blocks=245 insts=1371 cryptosafe=0 main=false` |
| `src/cert_oracle/cert_oracle_test.zed` | PASS | `ok: functions=266 structs=24 consts=89 blocks=3071 insts=17887 cryptosafe=0 main=false` |
| `src/cert_oracle/domain_replayer.zed` | PASS | `ok: functions=20 structs=5 consts=3 blocks=322 insts=1476 cryptosafe=0 main=false` |
| `src/cert_oracle/parity_driver.zed` | PASS | `ok: functions=54 structs=14 consts=31 blocks=786 insts=4572 cryptosafe=0 main=true` |
| `src/cert_oracle/runtime_replayer.zed` | PASS | `ok: functions=32 structs=10 consts=4 blocks=505 insts=2406 cryptosafe=0 main=false` |
| `src/cert_oracle/tests/cert_oracle_full_tests.zed` | PASS | `ok: functions=261 structs=24 consts=87 blocks=3157 insts=17644 cryptosafe=0 main=true` |

## 3. High & Critical Soundness, Security, and Taint Findings

### F-01 [CRITICAL — Soundness]: Unbound `#assume` & Unverified `#abvRow` / `#fpInterval` Axioms in Alethe Verifier
- **Location**: `src/smt/lrat_alethe.zed:387-397`, `src/smt/lrat_alethe.zed:429-456`
- **Root Cause**:
  1. In `alethe_apply_step` (`src/smt/lrat_alethe.zed:387-394`), any `#assume` step with non-negative literals and `premises.len == 0` is unconditionally inserted into `db`, and if `st.clause.len == 0` it directly sets `derived_empty = true`. `verify_alethe_proof` never verifies that `#assume` steps correspond to `ap.orig_clauses` / `ap.orig_ids` or `ap.lrat.orig_clauses`.
  2. In `alethe_apply_step` (`src/smt/lrat_alethe.zed:395-397`), `#abvRow` and `#fpInterval` steps insert arbitrary non-empty clauses into `db` with zero premise or semantic verification.
  3. While `verify_alethe_proof` (`src/smt/lrat_alethe.zed:430`) cross-checks `verify_lrat_proof(ap.lrat) == #valid`, it never verifies that `ap.steps` matches `ap.lrat`.
- **Impact**: An `AletheProof` can pair an unrelated valid trivial `LratProof` with fabricated `ap.orig_clauses` and a single `#assume` empty clause (or fabricated `#abvRow`/`#fpInterval` contradictions) and pass `verify_alethe_proof` with `#valid`.
- **Remediation**: Enforce 1-to-1 structural equality between `#assume` steps, `ap.orig_clauses`/`ap.orig_ids`, and `ap.lrat.orig_clauses`; require explicit theory-lemma witness replay (or disallow unverified `#abvRow`/`#fpInterval` axioms) before inserting clauses into `AletheDb`.

### F-02 [HIGH — Soundness]: Unbound Original Formula in `certify_sat_result`, `certify_bv_result`, and `certify_abv_result`
- **Location**: `src/smt/core.zed:62-71`, `src/smt/core.zed:80-91`, `src/smt/core.zed:138-149`
- **Root Cause**: On `#unsat(cert)`, `certify_sat_result` (`src/smt/core.zed:67`), `certify_bv_result` (`src/smt/core.zed:87`), and `certify_abv_result` (`src/smt/core.zed:145`) invoke `verify_lrat_proof(cert) == #valid` without checking that `cert.orig_clauses` matches the caller's input CNF `clauses` (or the bit-blasted CNF of `arena`/`prob`).
- **Impact**: An untrusted or pluggable backend (`cdcl_solve_pluggable`) can return a valid LRAT refutation of an unrelated trivial UNSAT formula and be certified as `#unsatVerified`.
- **Remediation**: Add `verify_lrat_proof_for_formula(clauses, cert)` that verifies `cert.orig_clauses` equals `clauses` (up to clause ID mapping) before returning `#unsatVerified`.

### F-03 [HIGH — Soundness]: Unverified Branch-and-Bound UNSAT Certificates in `QF_LIA`
- **Location**: `src/smt/theory_bv_lia.zed:205-212`, `src/smt/theory_bv_lia.zed:423-426`, `src/smt/theory_bv_lia.zed:454-463`
- **Root Cause**: `certify_lia_int_result` (`src/smt/theory_bv_lia.zed:210`) unconditionally returns `#unsatBranch(certs:)` without validating any `FarkasCert` in `certs` or checking that the Branch-and-Bound split tree covers the integer domain. Likewise, `solve_linked_loop` (`src/smt/theory_bv_lia.zed:423-426`) discards `certs` (`_ = certs.len;`) without re-checking them.
- **Impact**: A malformed or empty `certs: []` list is accepted as a certified `#unsatBranch` refutation.
- **Remediation**: Record the explicit Branch-and-Bound split tree `(var, floor, ceil)` alongside each leaf `FarkasCert`, and verify every leaf Farkas certificate against `ineqs + branch_cuts` in `certify_lia_int_result`.

### F-04 [HIGH — Soundness]: 63/64-Bit Signed Integer Overflow Collapses `bv_wrap`, `bv_mask`, and `BvDomain`
- **Location**: `src/smt/theories/bv_terms.zed:61-77`, `src/smt/theories/bv_terms.zed:94-115`, `src/smt/theory_bv_lia_dom.zed:65`, `src/smt/theory_bv_lia_dom.zed:134`, `src/smt/theory_bv_lia_dom.zed:196`, `src/smt/theory_bv_lia_dom.zed:306-309`, `src/fuzz_smt/smt_bridge.zed:69`
- **Root Cause**: Under Stage1 native 64-bit signed `int` (`i64`) semantics, `bv_pow2(63)` (`src/smt/theories/bv_terms.zed:61-67`) overflows to `INT64_MIN` (`< 0`), and `bv_pow2(64)` wraps to `0`. Consequently:
  - `bv_wrap(x, 63)` and `bv_wrap(x, 64)` (`src/smt/theories/bv_terms.zed:73-77`) evaluate `m > 0` as `false` and return **`0`** for every input `x`.
  - `bv_mask(64)` (`src/smt/theories/bv_terms.zed:70`) evaluates `0 - 1 = -1`, causing `bv_dom_top(64)` (`src/smt/theory_bv_lia_dom.zed:65`) to construct `BvDomain(lo: 0, hi: -1)` (an empty/contradictory domain!).
  - `bv_bitwise_op` (`src/smt/theories/bv_terms.zed:94-115`) collapses all 63/64-bit bitwise operations to `0`.
  - `transfer_arith` (`#bvAdd`, `src/smt/theory_bv_lia_dom.zed:134`: `da.hi + db.hi <= mask`) and `transfer_bitwise_shift` (`#bvShl`, `src/smt/theory_bv_lia_dom.zed:196`: `da.hi * p <= mask`) perform unchecked `i64` arithmetic that can wrap negative, flipping overflow guards and yielding false `#provedUnsat`.
  - `src/fuzz_smt/smt_bridge.zed:69` sets `BV_WIDE_BITS = 64`, directly exercising width-64 `BvNode`s.
- **Impact**: Silent mis-evaluation and false `#provedUnsat` for 63-bit and 64-bit bitvectors in Stage1 native execution.
- **Remediation**: Implement `bv_mask`/`bv_wrap`/`bv_bitwise_op` using bit-shifts/bitwise ops safe for `w <= 64` (or restrict `BvNode.width` to `int[1..=62]` under `i64`), and guard `da.hi + db.hi <= mask` via `da.hi <= mask - db.hi` and `da.hi * p <= mask` via `da.hi <= mask div p`.

### F-05 [HIGH — Soundness]: `QF_FP` Interval `NaN`-Poisoning, False-UNSAT on `#fpIsFinite`, Directed-Rounding Backward Contraction, and Tolerance-Based Model Check
- **Location**: `src/smt/theory_abv_fp.zed:156`, `src/smt/theory_abv_fp.zed:174-187`, `src/smt/theory_abv_fp.zed:219`, `src/smt/theory_abv_fp.zed:253-271`, `src/smt/theory_abv_fp.zed:360-365`, `src/smt/theory_abv_fp.zed:372-399`, `src/smt/theory_abv_fp.zed:424-439`
- **Root Cause**:
  1. `fp_iv_mul` (`src/smt/theory_abv_fp.zed:255-269`) computes `p1..p4 = a.{lo,hi} * b.{lo,hi}`. When an endpoint is `0.0` and the other is `+/-Inf`, IEEE-754 produces `NaN`, and `if p1 < p2 { p1 } else { p2 }` propagates `NaN` into `lo`/`hi`, poisoning subsequent interval comparisons.
  2. `#fpIsFinite(v)` (`src/smt/theory_abv_fp.zed:360-365`) replaces any interval with non-finite `cur.lo` or `cur.hi` (e.g., `[-Inf, +Inf]`) with `fp_iv_empty()`, causing **false UNSAT** on satisfiable finite-variable constraints.
  3. `#fpAddEq` / `#fpSubEq` backward contraction (`src/smt/theory_abv_fp.zed:379-382`, `393-396`) reuses the forward rounding mode `rm` instead of the dual outward rounding direction. Under `#rtp` (`fp_widen_lo` does not widen downward at line 177), inverting `dst = a +_rtp b` can unsoundly clip valid lower bounds.
  4. `fp_verify_model` (`src/smt/theory_abv_fp.zed:424-439`) ignores `rm` (`rm: _`) and checks equality/ordering with a fixed absolute tolerance `FP_ZERO_TOL = 1.0e-12` (lines 156, 219, 308, 425), admitting non-solutions within `1e-12` as `#sat`.
- **Impact**: Both false UNSAT (soundness failure on `#fpIsFinite` / directed rounding) and false SAT (tolerance-admitted non-models / ignored rounding modes).
- **Remediation**: Guard `0.0 * Inf` explicitly in `fp_iv_mul` without `NaN` endpoints; clamp `#fpIsFinite` bounds to `[-DBL_MAX, +DBL_MAX]` rather than `fp_iv_empty()`; always widen outward in both directions for backward contractors; evaluate exact IEEE-754 semantics per `rm` in `fp_verify_model`.

### F-06 [HIGH — Security / Taint / Attestation]: Forgeable 60-Bit FNV Digest, Unbound Payload & Incomplete Trace/Select Taint in `cert_oracle/binary_replayer.zed`
- **Location**: `src/cert_oracle/binary_replayer.zed:69-92`, `src/cert_oracle/binary_replayer.zed:96-114`, `src/cert_oracle/binary_replayer.zed:157`, `src/cert_oracle/binary_replayer.zed:170-192`, `src/cert_oracle/binary_replayer.zed:280-321`
- **Root Cause**:
  1. **Forgeable digest** (`lines 69-92, 205-225, 303-318`): `hash_mix_half` is a 60-bit FNV-1a-style linear/multiplicative mixer (`x * 0x1000001B3 & 0x0FFFFFFFFFFFFFFF` with a single 27-bit shift-xor). Because `0x1000001B3` is odd (invertible mod $2^{60}$) and `x ^ (x >> 27)` is a bijection on 60 bits, preimages and forged `CertBundle` digests are algebraically computable in $O(1)$ time.
  2. **Unbound attestation codes** (`lines 280-321`): `verify_cert_bundle_bytes` only checks `d_code > 0 && r_code > 0 && ct_code > 0` plus the 60-bit checksum; it never replays or binds `payload` to actual domain/runtime/CT verdicts.
  3. **Incomplete CT trace digest** (`line 157`): `replay_mop_constant_time` mixes only `(dt * 4 + ta * 2 + tb)` into `acc_hash`, omitting instruction `kind`, register indices (`dst`, `src_a`, `src_b`), and `init_secret`.
  4. **Missing 3rd operand taint for `#selectDit`** (`lines 29, 100`): `MOpInstr` has only `(src_a, src_b)`, so a 3-operand conditional select (`select(cond, a, b)`) cannot independently track condition-register taint.
  5. **Single-point peephole check** (`lines 170-192`): `replay_bv_peephole` validates only one concrete sample `(sample_x, claimed_y)` rather than universal equivalence over `[0, 2^w - 1]`.
- **Impact**: `CertBundle` provides accidental corruption detection only, not cryptographic tamper-evidence or unforgeable attestation; distinct `MOp` traces collide on identical digests.
- **Remediation**: Replace `hash_mix` with a cryptographic hash (e.g., SHA-256 / BLAKE3 from `libzed` crypto) + keyed MAC/signature for tamper-evidence; hash full `MOpInstr` fields and `init_secret` into the CT trace digest; add `src_c` to `MOpInstr` for `#selectDit`.

### F-07 [HIGH — Security / Taint]: Trivially Bypassable `@cryptosafe` Policy Checker & Broken Severity Lattice in `zed_diff_oracle.zed`
- **Location**: `src/fuzz_smt/zed_diff_oracle.zed:106-169`, `src/fuzz_smt/zed_diff_oracle.zed:207-232`
- **Root Cause**:
  1. In `check_cryptosafe_policy` (`src/fuzz_smt/zed_diff_oracle.zed:141-143`), a line containing `"@cryptosafe"` executes `armed' = true` and skips the `else if` branches — so a single-line `@cryptosafe` function (e.g., `@cryptosafe f(s: int) -> int = if s > 0 { 1 } else { 0 };`) completely bypasses violation checking.
  2. `has_cryptosafe_violation_line` (`lines 106-110`) checks literal substrings `"if "`, `"match "`, `"while "`, `"loop "`, `"[secret"`, missing `if(`, `for`, variable-time `div`/`mod`/`/`, and secret-indexed arrays with any variable name not starting with `secret`.
  3. `line_brace_delta` (`lines 113-121`) counts raw ASCII `{`/`}` without ignoring comments or string literals, allowing a `}` inside a comment/string to prematurely terminate `in_body` (`line 159`).
  4. `evaluate_differential` (`lines 207-232`) documents a severity lattice `#oracleVerifyErr > #oracleCrash > #oracleLeak > #oracleDivergence > #oracleOk` (`line 10`), but `while i < n && verdict == #oracleOk` (`line 211`) short-circuits on the **first** failing mode in list order rather than computing the lattice maximum across all modes.
- **Impact**: False-negative `@cryptosafe` audit passes in fuzzing/differential testing and under-reported severity when a lower-severity failure precedes a crash or verification error.
- **Remediation**: Parse `@cryptosafe` items via AST/token stream (or check the `@cryptosafe` line itself for `=`/`{` and violations, strip strings/comments, and check `for`/`div`/`mod`); evaluate all `outcomes` in `evaluate_differential` and retain the maximum-severity verdict.

---

## 4. Medium & Low Soundness, Taint, and Perceus RC Findings

### F-08 [MEDIUM — Soundness / Memory Safety]: Silent Hash-Table Wipe on OOB in `tla_model/checker.zed`
- **Location**: `src/tla_model/checker.zed:50-54`, `src/tla_model/checker.zed:76`, `src/tla_model/checker.zed:146-148`, `src/tla_model/checker.zed:324-325`
- **Root Cause**:
  1. `si` (`line 76`) falls back to `@sentinel []` on `#outOfBounds`. In `visited_grow` (`lines 146-148`), `slot = probe_insert_slot(nk, ni, new_mask, key)` is passed to `si(nk, slot, key)` without guarding `slot != -1`; any duplicate key or full table silently wipes `nk`/`ni` to `[]`.
  2. `next_pow2` (`lines 50-54`) doubles `cap` without an upper-bound guard; `min_cap >= 2^62` overflows `i64` to negative and loops indefinitely.
  3. `run_bfs` (`lines 324-325`) returns `CheckReport(..., bound_hit: true)` when `max_states <= 0` without checking `inv_fn(init_state)`.
- **Remediation**: Guard `slot != -1` in `visited_grow`; cap `next_pow2` below `2^62`; check `inv_fn(init_state)` before returning `bound_hit: true` (or reject `max_states <= 0` with an error atom).

### F-09 [MEDIUM — Soundness / Modeling Scope]: `#uniqueReuse` Quiescence Assumption in `heap_iter_drop.zed`
- **Location**: `src/tla_model/heap_iter_drop.zed:220`, `src/tla_model/heap_iter_drop.zed:328`
- **Root Cause**: `heap_rc_steps_raw` (`line 220`) restricts `#uniqueReuse` to `rc == 1 && reader_state == 0 && reused_once == 0`. Because `#readerEnter` (`lines 238-253`) sets `reader_holds_ptr = 1` without incrementing `rc`, the model *assumes* Perceus unique-reuse checks QSBR reader quiescence (`reader_state == 0`) rather than verifying safety if runtime `#uniqueReuse` inspects only `rc == 1`. Additionally, `global_epoch` is bounded to `0..=2` (`#maxEpoch -> 2`), excluding epoch-counter wraparound.
- **Remediation**: Document explicitly that `#uniqueReuse` is sound only when guarded by reader quiescence (or add an ablation bug `#bugReuseWhileReaderActive` to verify detection).

### F-10 [MEDIUM — Perceus RC Performance / Reuse]: `@sentinel xs` Fallback Forces `RC=2` Copy-on-Write Across Hot Mutation Loops
- **Location**:
  - `src/smt/cdcl/types.zed:69`, `src/smt/cdcl/types.zed:72` (`set_int`, `set_bool`)
  - `src/smt/theories/lia_simplex.zed:44` (`set_rat`)
  - `src/smt/theory_abv_fp.zed:322` (`tighten_iv`)
  - `src/smt/theories/bv_blast.zed:303` (`var_lits.set`)
  - `src/fuzz_smt/corpus_shrink.zed:88`, `src/fuzz_smt/smt_bridge_lia.zed:18`, `src/fuzz_smt/taint_infer.zed:317`, `src/fuzz_smt/unified_corpus_runner.zed:148`
- **Root Cause**: Writing `xs.set(idx, val) else #outOfBounds -> @sentinel xs` keeps `xs` live across the `.set(...)` call for the `#outOfBounds` fallback branch. Under Perceus RC, this bumps `RC(xs)` from `1` to `2` prior to `.set(...)`, defeating in-place mutation and forcing an `O(N)` array copy on every update (contrast `src/tla_model/checker.zed:75-76`, which notes this exact RC=1 issue).
- **Remediation**: Bounds-check `if idx >= 0 && idx < xs.len` (or refine `idx: int[0..<xs.len]`) so `xs` is uniquely owned (`RC=1`) at the `.set` call site without keeping a second live reference in the fallback arm.

### F-11 [MEDIUM — Taint / Fuzzing]: Convex-Hull Over-Tainting, Dedup Key Collision, and Public `negate_guard_op` No-Op
- **Location**: `src/fuzz_smt/taint_infer.zed:63-73`, `src/fuzz_smt/taint_infer.zed:308`, `src/fuzz_smt/concolic.zed:60-61`, `src/fuzz_smt/concolic.zed:139`
- **Root Cause**:
  1. `taint_merge` (`taint_infer.zed:63-73`) takes the convex hull `[min_start, max_end)` of two spans; combining distant bytes (e.g., byte 0 and byte 100) marks all intervening bytes tainted and misclassifies the span in `classify_trace_event`.
  2. `infer_fields_from_trace` (`taint_infer.zed:308`) computes `key = inf.offset * 65536 + inf.width`; spans with `width >= 65536` collide with adjacent offsets.
  3. Public `negate_guard_op` (`concolic.zed:60-61`) silently returns `#opBitMaskEq` and `#opShiftEq` unchanged instead of refusing or encoding negated variants.
- **Remediation**: Track multi-span bitsets or cap merge distance; key `seen` by a composite struct or 64-bit collision-free pair; restrict `negate_guard_op` to relational ops or return a typed union.

### F-12 [MEDIUM — Soundness / Arithmetic]: Unchecked `i64` Arithmetic in Bellman-Ford, `Rat` Simplex/Farkas, and `int_to_ascii`
- **Location**: `src/smt/theories/lia_farkas.zed:122-170`, `src/smt/theories/lia_farkas.zed:277`, `src/smt/theories/lia_simplex.zed:384`, `src/smt/lrat_alethe.zed:68`
- **Root Cause**:
  1. `idl_solve_bellman_ford` (`lia_farkas.zed:277`) computes `cand = dv + dc.bound` with unchecked `i64` addition (overflow on extreme bounds can mask a negative cycle; mitigated in `core.zed` by `verify_lia_int_model` on `#sat`).
  2. `verify_farkas_cert` (`lia_farkas.zed:122-170`) and `simplex_pivot` (`lia_simplex.zed:162-236`) rely on `src/math/num.zed` `Rat` (`rat_add`/`rat_mul`/`rat_cmp`), which performs unchecked `i64` cross-multiplication under Stage1 native codegen (can overflow on deep pivots or large denominators).
  3. `lia_solve_int` (`lia_simplex.zed:384`) uses `rv.num div den` despite importing `floor_div` on line 8 (safe only if `div` is strictly Euclidean/floor for negative `rv.num`; using `floor_div` makes intent explicit).
  4. `int_to_ascii` (`lrat_alethe.zed:68`) negates `-n`, which overflows for `INT64_MIN` and outputs `"-"`.
- **Remediation**: Use checked arithmetic (`safe_add_checked`/`safe_mul_checked` or `BigInt` promotion) for Farkas/Simplex `Rat` verification and Bellman-Ford relaxation; use `floor_div(rv.num, den)` at `lia_simplex.zed:384`; handle `INT64_MIN` in `int_to_ascii`.

### F-13 [LOW — Soundness / Capability Hygiene]: Empty RC Trace Acceptance & Implicit `PortCaps = []`
- **Location**: `src/cert_oracle/runtime_replayer.zed:96`, `src/cert_oracle/runtime_replayer.zed:114-139`, `src/fuzz_smt/zed_fuzz_cli.zed:330,345`
- **Root Cause**:
  1. `replay_perceus_rc_trace` (`runtime_replayer.zed:114-139`) accepts an empty `ops: []` trace as `#ok` (whereas `replay_lex_termination` at line 78 and `replay_wavefront_2d` at line 177 fail closed with `#lengthMismatch` on empty input), and increments `cur_rc + 1` (`line 96`) without overflow checks.
  2. Only 8 of the 68 files (`unified_corpus_runner.zed`, `zed_ast_gen.zed`, `zed_diff_oracle.zed`, `zed_fuzz_gen.zed`, `zed_prog_shrink.zed`, and 3 `fuzz_smt/tests/*` files) enforce `PortCaps = [];` via a module-level declaration; 59 files state `PortCaps = []` only in doc-comments (1 CLI file `zed_fuzz_cli.zed` uses `MainArgs` for stdio).
- **Remediation**: Decide whether empty RC traces should fail closed with `#lengthMismatch` for consistency; add explicit `PortCaps = [];` declarations to all pure library modules so the compiler enforces zero ambient capabilities mechanically.

---

## 5. Positive Security & Soundness Invariants Verified
- **Zero `unsafe` / FFI / Ambient I/O**: Across all 68 files, zero `unsafe`, `extern`, FFI, shell/process execution, or filesystem/network port capabilities appear (only `src/fuzz_smt/zed_fuzz_cli.zed` takes `MainArgs` for CLI stdio).
- **Overflow-Safe Domain Replay in `cert_oracle/domain_replayer.zed`**: `safe_add_checked` (`lines 59-66`) and `safe_mul_checked` (`lines 76-85`) bound operands to `[-2^62+1, 2^62-1]`, preventing signed `i64` overflow in interval addition, Farkas witness replay (`replay_farkas_witness`, `replay_farkas_1d`), and 2D unimodular wavefront determinants (`runtime_replayer.zed:142-158`).
- **Fail-Closed Division & Shift Replay**: `replay_div_safe` (`domain_replayer.zed:193-206`) properly rejects divisor intervals spanning `0` (`#divByZeroRisk`) and `min_signed / -1` (`#divOverflowRisk`); `replay_shift_safe` (`lines 216-222`) enforces `[0, bit_width - 1]`.
- **Independent Model Verification**: `verify_sat_model` (`cdcl/lrat.zed:44-53`), `verify_lia_rat_model` / `verify_lia_int_model` (`theories/lia_farkas.zed:69-102`), `bv_eval_model` (`theories/bv_terms.zed`), and `abv_verify_root` (`theories/abv.zed`) provide independent `#sat` model checking (subject to F-04 for 63/64-bit BV and F-05 for `QF_FP`).
