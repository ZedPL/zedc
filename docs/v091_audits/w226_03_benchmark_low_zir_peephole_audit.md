# Wave 226.03 — Empirical Benchmark Low-ZIR & Peephole Optimization Audit

- **Scope**: Live Low-ZIR (`zed/backend/x64_full/ir.zed`, 70 opcodes `0..=69`) and lowered x86-64 ELF64 machine-code audit across **20 diverse real benchmark programs** from `ZedPL/zed-benchmarks` compiled with `s1_v25` (`zed-stage1 0.9.0`, pure-Zed x86-64 ELF64).
- **Pipeline Audited**: `zed/selfhost/stage1_driver/compiler.zed` (`optimize_workspace_full` -> `bp_pipeline_seq` -> `v4_optimize_workspace`) and `zed/backend/x64_full/pipeline.zed` (`compile_ir_func_policy` -> `compile_scalar_unit`).
- **Primary Deliverable**: Ranked specification of **12 final Low-ZIR peephole rules (`P1`–`P12`)** targeting both **code-size reduction** (target `-22%` to `-38%` `.text`) and **runtime speedup** (target `+12%` to `+45%` across numeric, RC/allocation, parser, compression, and crypto hot loops), with strict IEEE-754, BigInt, Perceus RC, `@cryptosafe`, and Valgrind/taint soundness preconditions.

---

## 1. Live Benchmark Corpus & Aggregate Metrics

All 20 benchmarks below were compiled cleanly with `s1_v25 emit-obj <bench.zed> <out.o>` and analyzed with `size`, `nm -S`, and `objdump -dr -M intel`. Two additional benchmarks were checked for completeness:
- `hurwitz_ad_shootout/zed/main.zed` currently rejects at `s1_v25` IR validation (`backend error: invalid Low-ZIR for quantize_f64`); numeric Hurwitz and AD coverage is provided by `hurwitz_quat_rotate` and `ad_grad_rosenbrock`.
- `zedqlite_vs_sqlite/zed/main.zed` requires a sibling `libzed/src/zedqlite/value.zed` checkout; reactive/DB-style and concurrency coverage is provided by `dbsp_reactive_window`, `event_loop_pipeline`, and `parallel_worksteal_reduce`.

### 1.1 Per-Benchmark Low-ZIR & Lowered Machine-Code Telemetry (20 Benchmarks, 336 Functions)

| Benchmark | Category | `.text` (B) | Fns | Insns | `g_s1_bi` | `ZEDBI` Tag | `s1_int_*` | `s1_rc_drop` | Inline RC | Dead `setcc`+`cmov` | Dup `movabs` | Self-Store Phi | FMA Cand | `ret` Epilogues | `[rbp-X]` Spills |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `hurwitz_quat_rotate` | Numeric/Hurwitz | 14,299 | 11 | 3,435 | 23 | 16 | 56 | 49 | 93 | 7 | 48 | 9 | 46 | 18 | 451 (13.1%) |
| `ad_grad_rosenbrock` | Numeric/AD | 15,011 | 13 | 3,692 | 31 | 24 | 77 | 49 | 96 | 3 | 105 | 3 | 25 | 27 | 381 (10.3%) |
| `nbody` | Numeric/FP | 25,168 | 19 | 5,667 | 21 | 17 | 53 | 34 | 73 | 8 | 82 | 9 | 273 | 28 | 1,074 (19.0%) |
| `mandelbrot` | Numeric/FP | 38,047 | 11 | 8,616 | 97 | 38 | 197 | 35 | 85 | 12 | 177 | 5 | 178 | 63 | 2,355 (27.3%) |
| `spectral_norm` | Numeric/FP | 27,335 | 13 | 6,290 | 56 | 29 | 158 | 36 | 97 | 25 | 95 | 11 | 14 | 22 | 1,222 (19.4%) |
| `linalg_dense_matmul` | Numeric/Linalg | 40,885 | 20 | 9,748 | 127 | 71 | 250 | 94 | 182 | 23 | 143 | 12 | 42 | 31 | 1,729 (17.7%) |
| `fft_radix2` | Numeric/DSP | 40,167 | 28 | 9,414 | 100 | 63 | 236 | 96 | 162 | 32 | 184 | 34 | 86 | 51 | 1,753 (18.6%) |
| `binary_trees` | DS/Alloc/RC | 17,830 | 10 | 4,219 | 69 | 35 | 88 | 68 | 74 | 17 | 69 | 39 | 0 | 26 | 729 (17.3%) |
| `b_tree_ordered_set` | DS/Alloc/RC | 41,102 | 18 | 9,976 | 166 | 26 | 247 | 150 | 340 | 20 | 36 | 22 | 0 | 54 | 1,505 (15.1%) |
| `hashmap_word_counts` | DS/Hash/RC | 17,023 | 16 | 4,305 | 68 | 26 | 145 | 109 | 156 | 12 | 37 | 8 | 0 | 36 | 604 (14.0%) |
| `json_parse_stream` | Parser/String | 35,673 | 19 | 9,165 | 87 | 65 | 242 | 136 | 144 | 14 | 219 | 45 | 0 | 117 | 866 (9.4%) |
| `regex_nfa_dfa` | Parser/Automata | 24,929 | 17 | 6,420 | 69 | 36 | 141 | 102 | 110 | 58 | 80 | 17 | 0 | 90 | 524 (8.2%) |
| `fannkuch_redux` | Perm/Array | 35,471 | 20 | 8,351 | 76 | 44 | 369 | 41 | 88 | 7 | 56 | 29 | 0 | 83 | 2,496 (29.9%) |
| `graph_dijkstra` | Graph/Heap | 33,847 | 18 | 7,898 | 88 | 52 | 326 | 75 | 158 | 16 | 95 | 35 | 0 | 44 | 1,595 (20.2%) |
| `lz4_block_codec` | Compression | 46,287 | 28 | 11,413 | 131 | 99 | 351 | 87 | 141 | 66 | 155 | 31 | 0 | 71 | 1,547 (13.6%) |
| `crypto_sha256_blake3` | Crypto/Hash | 159,952 | 31 | 39,286 | 608 | 295 | 1,144 | 1,331 | 1,866 | 7 | 424 | 3 | 0 | 49 | 4,922 (12.5%) |
| `cryptosafe_chacha20` | Crypto/`@cryptosafe` | 15,125 | 11 | 3,716 | 49 | 16 | 234 | 106 | 109 | 9 | 69 | 3 | 0 | 22 | 522 (14.0%) |
| `dbsp_reactive_window` | Reactive/DB | 26,535 | 11 | 5,916 | 84 | 48 | 167 | 90 | 122 | 3 | 59 | 53 | 0 | 25 | 1,491 (25.2%) |
| `event_loop_pipeline` | Concurrency/Event | 27,794 | 13 | 6,135 | 83 | 30 | 224 | 102 | 144 | 24 | 31 | 31 | 0 | 30 | 1,509 (24.6%) |
| `parallel_worksteal_reduce` | Concurrency/Par | 11,639 | 9 | 2,987 | 43 | 17 | 86 | 52 | 56 | 4 | 39 | 9 | 0 | 21 | 298 (10.0%) |
| **TOTAL (20 benchmarks)** | **4 categories** | **694,119** | **336** | **166,649** | **2,076** | **1,047** | **4,791** | **2,842** | **4,296** | **367** | **2,203** | **408** | **664** | **908** | **27,573 (16.5%)** |

Additional corpus-wide totals across the 20 benchmarks:
- Total `movabs` 64-bit constant materializations: **3,324** (**2,203 duplicates = 66.3%**).
- Total `2^40` (`0x10000000000`) loop-bound range-clamp checks: **299**.
- Total `and reg, 0xff` byte-masking operations: **334**.
- Total fallthrough `jmp` to immediately-following instruction: **74** (30 in `regex_nfa_dfa` alone).
- Total integer `idiv`/`div` instructions: **91**.
- Total fresh-allocation (`s1_arr_empty`/`s1_box_alloc`) followed immediately by redundant null/uniqueness `[reg-0x10]` checks: **31**.
- Top external runtime call relocations: `s1_rc_drop` (**2,842**), `g_s1_bigint_active` (**2,076**), `s1_int_drop` (**2,062**), `s1_str_concat` (**1,280**), `s1_int_cmp_slow` (**543**), `s1_str_from_codepoint` (**508**), `s1_int_bitand` (**488**), `s1_int_add_slow` (**468**), `s1_int_sub_slow` (**354**), `s1_arr_get_checked` (**303**), `s1_int_dup` (**282**), `s1_int_shr` (**247**), `s1_arr_push_rc` (**198**), `s1_arr_set_checked_rc` (**134**), `s1_int_mul_slow` (**122**), `s1_arr_empty` (**120**), `s1_box_alloc` (**93**), `s1_arr_get_unchecked` (**79**).

### 1.2 Pipeline Wiring Discovery (30 of 35 Wave v9–v13 Passes Unwired)

Auditing `zed/selfhost/stage1_driver/compiler.zed`, `ir_opt_pipeline.zed`, `ir_opt_pipeline_beyond_perceus.zed`, and `check_infer_v4_ext.zed` revealed a major structural root cause: **30 of 35 Wave v9–v13 Low-ZIR optimization modules in `zed/selfhost/stage1_driver/` have 0 references in the active compilation pipeline** (e.g., `ir_opt_v9_bitwise_idioms`, `ir_opt_v9_block_layout`, `ir_opt_v9_cold_outline`, `ir_opt_v11_cmov_ifconv_and_div`, `ir_opt_v12_avx2_fma_unroll4`, `ir_opt_v12_branchless_cmov_select`, `ir_opt_v12_const_fold_strength_red`, `ir_opt_v12_flat_arr_ptr_hoist`, `ir_opt_v12_i64_range_narrow`, `ir_opt_v12_loop_cow_hoist`, `ir_opt_v13_dead_tag_branch_elim`, `ir_opt_v13_loop_licm_pure`). Similarly, in the x86-64 backend, `zed/backend/x64_full/x64_shared_epilogue.zed:398` (`x64_shared_epilogue_stream`) is tested but never called from `zed/backend/x64_full/pipeline.zed`. Consolidating the highest-leverage rules into a single `O(n)` **Final Low-ZIR Peephole Pass** (plus wiring `x64_shared_epilogue_stream` and `setcc`-elision in `lower_ops_direct.zed`) eliminates the observed inefficiencies without multi-pass compile-time regression.

---

## 2. Exact Observed Inefficiencies Catalog (Quoted Low-ZIR & Lowered Code)

Each category below pairs the **exact Low-ZIR SSA pattern** (using opcodes from `zed/backend/x64_full/ir.zed` and flag bits from `zed/backend/x64_full/lower_bigint.zed`) with **verbatim observed disassembly** from `s1_v25`-compiled benchmarks and exact compiler source locations.

### Category 1: Redundant Copies, No-Op Self-Store Phis, & Dead `setcc+movzx` Before `cmovcc`

#### 1A. Dead `IR_CMP` Materialization (`setcc + movzx`) Before Fused `IR_SELECT` (367 sites)
- **Root Cause**: `zed/backend/x64_full/lower_ops_direct.zed:423-450` lowers `IR_CMP` unconditionally to `cmp + setcc + movzx` even when its sole consumer is an immediately following `IR_SELECT` lowered via `cmovcc` using the same flags (`zed/backend/x64_full/opt_shrinkwrap_cmov.zed`).
- **Observed Low-ZIR (`lz4_block_codec :: zed$entry$lz4_compress`, `binary_trees :: zed$entry$make_tree`)**:
  ```zir
  v10 = IR_CMP[CC_G](v_n, v_zero)         ; sole use is v11!
  v11 = IR_SELECT(v10, v_n, v_zero)       ; lowers directly to cmovg using flags of v10
  ```
- **Verbatim Lowered x86-64 (`lz4_block_codec.o:4055-4060`, `binary_trees.o:205-21e`)**:
  ```asm
  4055: test   r8, r8
  4058: setg   r9b           ; DEAD: r9 never read! (4 bytes)
  405c: movzx  r9, r9b       ; DEAD: r9 never read! (4 bytes)
  4060: cmovg  r12, r8       ; reads flags directly from test r8, r8
  ```
  ```asm
  0205: cmp    r9, 0x20000000
  020c: setle  bl            ; DEAD (3 bytes)
  020f: movzx  rbx, bl       ; DEAD (4 bytes)
  0213: lea    r12, [r9+r9*1]
  0217: mov    r9, 0x40000000
  021e: cmovle r9, r12
  ```
- **Impact**: 7–8 bytes and 2 wasted instructions per site (`367` sites = ~2.8 KB `.text` + wasted ALU/rename slots in `lz4_block_codec` [66], `regex_nfa_dfa` [58], `fft_radix2` [32], `spectral_norm` [25]).

#### 1B. No-Op Self-Store Loop-Carried Phi Copies (408 sites)
- **Root Cause**: Loop headers carry invariant or unchanged state through `IR_BLOCK_PARAM` (`phi_dst = b_param_k, phi_src = b_param_k`) on conditional branches, and register allocation spills those block parameters to `[rbp-X]`. Because trivial self-edge phi pairs `(dst == src)` are not stripped before parallel-copy lowering (`zed/backend/x64_full/par_copy.zed`), the back-edge loads each unchanged slot into a GPR and immediately stores it back to the exact same slot.
- **Observed Low-ZIR (`json_parse_stream :: zed$entry$parse_record`)**:
  ```zir
  bb_hdr(v_i, v_s0, v_s1, v_s2, v_s3, v_acc, v_ok):
    ...
  bb_empty_chunk:
    v_i1 = IR_ADD(v_i, 1)
    IR_JMP bb_hdr(v_i1, v_s0, v_s1, v_s2, v_s3, v_acc, 0) ; 5 identity phi edges!
  ```
- **Verbatim Lowered x86-64 (`json_parse_stream.o:4a02-4a45`)**:
  ```asm
  4a02: mov    r14, QWORD PTR [rbp-0x50]
  4a06: mov    r15, QWORD PTR [rbp-0x58]
  4a0a: mov    r13, QWORD PTR [rbp-0x60]
  4a0e: mov    r12, QWORD PTR [rbp-0x68]
  4a12: mov    rdi, QWORD PTR [rbp-0x98]
  ...
  4a1f: mov    QWORD PTR [rbp-0x50], r14   ; self-store of unchanged [rbp-0x50]!
  4a23: mov    QWORD PTR [rbp-0x58], r15   ; self-store of unchanged [rbp-0x58]!
  4a27: mov    QWORD PTR [rbp-0x60], r13   ; self-store of unchanged [rbp-0x60]!
  4a33: mov    QWORD PTR [rbp-0x68], r12   ; self-store of unchanged [rbp-0x68]!
  4a37: mov    QWORD PTR [rbp-0x98], rdi   ; self-store of unchanged [rbp-0x98]!
  4a45: jmp    49b0
  ```
- **Impact**: `408` self-stores across the corpus (`dbsp_reactive_window` [53], `json_parse_stream` [45], `binary_trees` [39], `graph_dijkstra` [35], `fft_radix2` [34], `lz4_block_codec` [31], `event_loop_pipeline` [31], `fannkuch_redux` [29]).

---

### Category 2: Local Load-After-Store Forwarding & Spill/Reload Pressure

- **Observed Pattern**: `27,573` stack-frame memory operations (`[rbp-X]`, **16.5% of all emitted instructions**; **29.9%** in `fannkuch_redux`, **27.3%** in `mandelbrot`, **25.2%** in `dbsp_reactive_window`, **24.6%** in `event_loop_pipeline`, **20.2%** in `graph_dijkstra`).
- **Verbatim Lowered x86-64 (`mandelbrot.o :: zed$entry$mandel_pair:1abe-1aca`)**:
  ```asm
  1abe: movsd  QWORD PTR [rbp-0x78], xmm14   ; store zr2
  1ac4: movsd  xmm14, QWORD PTR [rbp-0x98]   ; load zi
  1aca: movsd  xmm5, QWORD PTR [rbp-0x78]    ; immediate reload of zr2 into xmm5!
  ```
- **Root Cause**: Duplicate `IR_CONST_F64` / `IR_CONST_I64` values (see Cat 5B) and un-hoisted loop invariants inflate live-range interference in `regalloc_fn` (`zed/backend/x64_full/regalloc.zed`), spilling loop-carried FP and index variables. Eliminating duplicate constants + identity phis + redundant BigInt guards directly shrinks live ranges before register allocation.

---

### Category 3: Redundant BigInt Guards, `ZEDBI` Tag Checks, Bounds Checks, & Fresh-Alloc Null/RC Checks

#### 3A. Uneliminated & Dominated `g_s1_bigint_active` Guards (2,076 sites) + `s1_int_*_slow` Bloat (4,791 calls)
- **Root Cause**: `zed/backend/x64_full/lower_bigint.zed:151-450` lowers every `IR_INT_CHECKED`-tagged integer op (`IR_ADD`, `IR_SUB`, `IR_MUL`, `IR_CMP`, `IR_AND`, `IR_SHR`, `IR_DIV`, `IR_MOD`) into a 16-byte fast-path guard (`mov r11, [rip+g_s1_bigint_active]; test r11, r11; jne cold_slow`) plus a 30–60 byte slow-path stub calling `s1_int_*_slow`. Even when `g_s1_bigint_active` was just verified `== 0` in the same basic block with zero BigInt-allocating calls in between, or when an integer induction variable is statically bounded (e.g., `i in 0..<50` in `mandel_pair`), the `IR_INT_CHECKED` flag survives.
- **Observed Low-ZIR (`mandelbrot :: zed$entry$mandel_pair` hot loop, `hurwitz_quat_rotate :: zed$entry$run_bench`)**:
  ```zir
  bb_loop(v_i: i64):                      ; v_i starts at 0, step +1, bound 50!
    v_50  = IR_CONST_I64(50)
    v_cmp = IR_CMP[CC_LT, imm=IR_INT_CHECKED](v_i, v_50) ; still marked IR_INT_CHECKED!
    IR_BR_IF(v_cmp, bb_body, bb_exit)
  ```
- **Verbatim Lowered x86-64 (`mandelbrot.o:19e0-19fb`, `hurwitz_quat_rotate.o:2b7b-2ba6`)**:
  ```asm
  ; mandelbrot.o :: zed$entry$mandel_pair (inner loop header — runs 50x per pixel!)
  19e0: mov    rsi, 0x32
  19e7: mov    r11, QWORD PTR [rip+g_s1_bigint_active]
  19ee: test   r11, r11
  19f1: jne    333f <slow_bigint_cmp>     ; 19.5 KB fn bloated by cold BigInt stubs!
  19f7: cmp    rdi, 0x32
  19fb: jge    1d9d
  ```
  ```asm
  ; hurwitz_quat_rotate.o :: zed$entry$run_bench (back-to-back dominated check, ZERO calls between!)
  2b7b: mov    r11, QWORD PTR [rip+g_s1_bigint_active]
  2b82: test   r11, r11
  2b85: jne    3045
  2b8b: cmp    rdi, 0x1
  2b8f: jge    2f7a
  2b95: mov    rsi, 0x1                   ; redundant: rsi already 1
  2b9c: mov    r11, QWORD PTR [rip+g_s1_bigint_active] ; DOMINATED DUPLICATE!
  2ba3: test   r11, r11
  2ba6: jne    2f82
  ```
- **Also observed in `regex_nfa_dfa.o:4964-49f7`**: Five `g_s1_bigint_active` checks in 150 bytes separated only by `s1_str_concat` calls (which can never allocate a BigInt).

#### 3B. Redundant `0x5a45444249` ("ZEDBI") Tag-Check + `2^40` Range-Check on Known-Small Values (1,047 + 299 sites)
- **Root Cause**: Lowering emits the raw Low-ZIR sequence `(v >> 24) != 0x5a45444249 && v <u 0x10000000000` for loop trip-count guards and checked decrements. No final Low-ZIR range/dominator peephole folds these when `v` is already proven in `[0, 14]` or dominated by an identical check.
- **Observed Low-ZIR (`lz4_block_codec :: zed$entry$lz4_compress:4064-4104`)**:
  ```zir
  ; r12 = clamp(n, 0, ...) and we just took the false edge of (r12 >= 15), so r12 in [0..=14]!
  v_tag = IR_CONST_I64(0x5a45444249)      ; "ZEDBI"
  v_sh  = IR_SAR(v_r12, 24)               ; ALWAYS 0 when r12 in [0..=14]!
  v_ok1 = IR_CMP[CC_NE](v_tag, v_sh)      ; ALWAYS 1!
  v_lim = IR_CONST_I64(0x10000000000)     ; 2^40
  v_ok2 = IR_CMP[CC_B](v_r12, v_lim)      ; ALWAYS 1!
  v_ok  = IR_AND(v_ok1, v_ok2)            ; ALWAYS 1!
  ```
- **Verbatim Lowered x86-64 (`lz4_block_codec.o:40d5-4104`)**:
  ```asm
  40d5: cmp    r12, 0xf
  40d9: jge    4e62                       ; fallthrough proves r12 in [0..14]!
  ...
  40e2: mov    r8, r12
  40e5: movabs rsi, 0x5a45444249          ; 10 bytes — ALWAYS != 0!
  40ef: sar    r8, 0x18
  40f3: cmp    rsi, r8
  40f6: setne  sil
  40fa: movabs rdi, 0x10000000000         ; 10 bytes — ALWAYS > 14!
  4104: cmp    r12, rdi
  ```
- **Impact**: ~45–55 bytes of dead code per site (`1,047` `ZEDBI` checks across the corpus, including `295` in `crypto_sha256_blake3`, `99` in `lz4_block_codec`, `71` in `linalg_dense_matmul`, `65` in `json_parse_stream`).

#### 3C. Redundant Null, RC-Uniqueness, & Header-Flag Checks on Fresh Allocations (31 sites)
- **Observed Low-ZIR (`lz4_block_codec :: zed$entry$lz4_compress:402f-40c0`)**:
  ```zir
  v_arr = IR_CALL(s1_arr_empty)           ; guaranteed non-null, rc == 1, flags == 0x4000!
  ; Immediately followed by inline push fast-path:
  v_nz  = IR_CMP[CC_NE](v_arr, 0)         ; REDUNDANT: fresh alloc is non-null
  IR_BR_IF(v_nz, bb_rc, bb_slow)
  v_rc  = IR_LOAD_I64(v_arr, -16)         ; REDUNDANT: fresh alloc has rc == 1
  v_u   = IR_CMP[CC_E](v_rc, 1)
  IR_BR_IF(v_u, bb_flg, bb_slow)
  v_flg = IR_LOAD_I64(v_arr, -8)          ; REDUNDANT: fresh alloc has canonical flags
  ```
- **Verbatim Lowered x86-64 (`lz4_block_codec.o:402f-40aa`)**:
  ```asm
  402f: call   s1_arr_empty
  ...
  4081: test   rdi, rdi                   ; redundant null check
  4084: je     4e3d
  408a: mov    rsi, QWORD PTR [rdi-0x10]  ; redundant rc == 1 check
  408e: cmp    rsi, 0x1
  4092: jne    4e3d
  4098: mov    rsi, QWORD PTR [rdi-0x8]   ; redundant flags check
  409c: and    rsi, 0x4008
  40a3: cmp    rsi, 0x4000
  40aa: jne    4e3d
  ```

---

### Category 4: Perceus RC Traffic & Loop-Invariant Retain/Release Pairs

- **Observed Corpus Totals**: **4,296** inline RC header accesses (`[reg-0x10]`), **2,842** `s1_rc_drop` calls, **2,062** `s1_int_drop` calls, and **282** `s1_int_dup` calls. In `crypto_sha256_blake3`, `s1_rc_drop` alone accounts for **1,331** calls and **1,866** inline RC header sequences, contributing heavily to its **159,952 B** `.text` footprint (`verify_vectors` = 62,673 B).
- **Observed Low-ZIR (`crypto_sha256_blake3 :: zed$entry$verify_vectors:cff1-d098`)**:
  ```zir
  v_buf = IR_CALL(s1_arr_empty)           ; loop-invariant non-null handle
  bb_loop(v_k):
    IR_BR_IF(v_k < v_lim, bb_body, bb_exit)
  bb_body:
    IR_CALL[imm=IR_RC_DUP_INLINE](s1_rc_dup, v_buf)  ; loop-invariant retain inside loop!
    ... (read-only / borrowed use of v_buf) ...
    IR_CALL[imm=IR_RC_DROP_INLINE](s1_rc_drop, v_buf); balanced release on same iteration!
  ```
- **Verbatim Lowered x86-64 (`crypto_sha256_blake3.o:d080-d094`)**:
  ```asm
  d080: cmp    r15, r14
  d083: jle    d0b6
  d085: test   rbx, rbx                   ; rbx = s1_arr_empty() -> loop-invariant & non-null!
  d088: je     d098
  d08a: mov    r10, QWORD PTR [rbx-0x10]  ; per-iteration RC retain on invariant buffer
  d08e: add    r10, 0x1
  d092: je     d098
  d094: mov    QWORD PTR [rbx-0x10], r10
  ```
- **Root Cause**: `ir_opt_rc_coalesce` and `ir_opt_sese_rc_cancel_fn` cancel intra-block and SESE pairs, but do not hoist balanced loop-invariant `(IR_RC_DUP_INLINE(v), IR_RC_DROP_INLINE(v))` pairs across loop bodies when `v` is never mutated or escaped inside the loop, nor do they strip `s1_int_dup`/`s1_int_drop` when `v` is proven to be a non-BigInt scalar `i64`.

---

### Category 5: Algebraic, Floating-Point, & Bitwise Peepholes

#### 5A. Unfolded Constant Floating-Point Expressions (`IR_CONST_F64` Arithmetic)
- **Root Cause**: `zed/selfhost/stage1_driver/ir_opt_sccp_eval.zed` and `ir_opt_scalar.zed` treat `IR_FADD`..`IR_FMA` as pure for DCE, **but implement zero IEEE-754 constant folding** for `IR_CONST_F64` operands.
- **Observed Low-ZIR (`hurwitz_quat_rotate :: zed$entry$run_bench:2baf-2c45`)**:
  ```zir
  v_w  = IR_CONST_F64(0x3feffe5c91d14e3c) ; 0.9998...
  v_x  = IR_CONST_F64(0x3f86872b020c49ba) ; 0.0110...
  v_w2 = IR_FMUL(v_w, v_w)                ; BOTH CONSTANTS — not folded!
  v_x2 = IR_FMUL(v_x, v_x)                ; BOTH CONSTANTS — not folded!
  v_s1 = IR_FADD(v_w2, v_x2)              ; BOTH CONSTANTS — not folded!
  ```
- **Verbatim Lowered x86-64 (`hurwitz_quat_rotate.o:2baf-2c45`)**:
  ```asm
  2baf: movabs rdi, 0x3feffe5c91d14e3c
  2bb9: movabs rsi, 0x3f86872b020c49ba
  2bc3: movq   xmm0, rdi
  2bc8: movq   xmm2, rsi
  2bcd: movsd  xmm1, xmm0
  2bd1: mulsd  xmm1, xmm0                 ; runtime multiply of compile-time constant!
  2bd5: movsd  xmm3, xmm2
  2bd9: mulsd  xmm3, xmm2                 ; runtime multiply of compile-time constant!
  2bfb: addsd  xmm1, xmm3                 ; runtime add of compile-time constants!
  ```

#### 5B. Duplicate 64-Bit Constant Materialization (`movabs`) Within Same Block/Function (2,203 / 3,324 = 66.3%)
- **Observed Low-ZIR (`mandelbrot :: zed$entry$mandel_pair:1a0c-1a8d`, `crypto_sha256_blake3 :: zed$entry$verify_vectors:d024-d035`)**:
  ```zir
  ; Inside mandel_pair hot loop body:
  v_two_a  = IR_CONST_F64(0x4000000000000000) ; 2.0
  v_two_b  = IR_CONST_F64(0x4000000000000000) ; DUPLICATE 2.0 in same block!
  v_four_a = IR_CONST_F64(0x4010000000000000) ; 4.0
  v_four_b = IR_CONST_F64(0x4010000000000000) ; DUPLICATE 4.0 in same block!
  ```
- **Verbatim Lowered x86-64 (`mandelbrot.o:1a0c-1a8d`, `crypto_sha256_blake3.o:d024-d035`)**:
  ```asm
  1a0c: movabs r10, 0x4000000000000000    ; 10 bytes
  1a16: movq   xmm0, r10
  1a1b: movabs r10, 0x4000000000000000    ; 10 bytes — IDENTICAL CONSTANT RE-LOADED!
  ...
  1a6b: movabs r10, 0x4010000000000000    ; 10 bytes
  1a81: movq   xmm6, r10
  1a86: movabs r10, 0x4010000000000000    ; 10 bytes — IDENTICAL CONSTANT RE-LOADED!
  ```
  ```asm
  d024: movabs rdi, 0x10000000000         ; 10 bytes
  d02e: movabs r9,  0x10000000000         ; 10 bytes — BACK-TO-BACK DUPLICATE!
  ```
- **Impact**: **2,203 duplicate `movabs`** instructions across 20 benchmarks = **22,030 bytes** of pure immediate bloat + unnecessary register clobbers inside hot loops (`crypto_sha256_blake3` [424], `json_parse_stream` [219], `fft_radix2` [184], `mandelbrot` [177], `lz4_block_codec` [155], `linalg_dense_matmul` [143]).

#### 5C. Redundant Bitwise Masking & Shift-Mask Chains (334 `and reg, 0xff` sites)
- **Observed Low-ZIR (`lz4_block_codec :: zed$entry$lz4_compress:4064-407a`)**:
  ```zir
  v_clamped = IR_SELECT(v_r12 < 15, v_r12, 15) ; known in [0..=15] -> known-zero bits [63:4]
  v_m1      = IR_AND(v_clamped, 0xff)          ; REDUNDANT: bits [63:8] already 0!
  v_sh      = IR_SHL(v_m1, 4)                  ; known in [0..=0xf0] -> known-zero bits [63:8]
  v_m2      = IR_AND(v_sh, 0xff)               ; REDUNDANT: bits [63:8] STILL 0!
  ```
- **Verbatim Lowered x86-64 (`lz4_block_codec.o:4064-407a`)**:
  ```asm
  4064: cmp    r12, 0xf
  4068: cmovl  rsi, r12
  406c: and    rsi, 0xff                  ; REDUNDANT (7 bytes)
  4073: shl    rsi, 0x4
  4077: mov    r8, rsi
  407a: and    r8, 0xff                   ; REDUNDANT (7 bytes)
  ```

#### 5D. Uncontracted `IR_FMUL` + `IR_FADD`/`IR_FSUB` FMA Candidates (664 sites) & `2.0 * x -> x + x`
- **Observed Totals**: **664** `mulsd` + `addsd`/`subsd` pairs across numeric benchmarks (`nbody` [273], `mandelbrot` [178], `fft_radix2` [86], `hurwitz_quat_rotate` [46], `linalg_dense_matmul` [42], `ad_grad_rosenbrock` [25], `spectral_norm` [14]).
- **Precision Note**: Under default strict IEEE-754 (`-ffp-contract=off`), `IR_FMUL + IR_FADD -> IR_FMA` MUST NOT fire automatically because single-rounding FMA changes ULP results; it is strictly gated on `@approx` / explicit FMA-contracted functions (and `TIER_V3_PLUS_MASK` host feature bit). In contrast, `IR_FMUL(2.0, x) -> IR_FADD(x, x)` IS bit-for-bit exact in IEEE-754 round-to-nearest-even for all finite values, signed zeros, subnormals, infinities, and quiet NaNs (eliminating the `2.0` constant register & `movabs` load in `mandel_pair`!).

---

### Category 6: Control-Flow, Branch Threading, & Cold Slow-Path Outlining

- **Fallthrough Jumps**: **74** unconditional `jmp` instructions targeting the immediately following instruction (`regex_nfa_dfa` [30], `json_parse_stream` [9], `crypto_sha256_blake3` [9], `lz4_block_codec` [8]).
- **Duplicate `cmp + setcc + movzx + test + cmov`**: Observed in `crypto_sha256_blake3.o:d03b-d06b`:
  ```asm
  d04f: test   rax, rax
  d052: setg   r8b
  d056: movzx  r8, r8b
  d05a: xor    r15d, r15d
  d05d: test   r8, r8                     ; REDUNDANT test of setg boolean!
  d064: cmovne r15, r9                    ; could be cmovg directly!
  ```
- **Cold Slow-Path Interleaving**: Although `ir_opt_cold_layout` runs at step 27 of `bp_pipeline_seq`, `v4_optimize_workspace` re-runs inlining and cleanup afterward, leaving cold BigInt/OOB/RC-drop blocks interleaved or duplicated per callsite instead of merged/outlined to a single shared cold tail per function.

---

### Category 7: Duplicate Epilogues & Tail-Merging (908 `ret`s Across 336 Functions)

- **Observed Corpus Metric**: **908 `ret` epilogues** across **336 functions** (average **2.70 epilogues/fn**; worst offenders: `json_parse_stream` **117 `ret`s / 19 fns = 6.2/fn**, `regex_nfa_dfa` **90 / 17 = 5.3/fn**, `mandelbrot` **63 / 11 = 5.7/fn**, `fannkuch_redux` **83 / 20 = 4.2/fn**, `b_tree_ordered_set` **54 / 18 = 3.0/fn**).
- **Root Cause**: Each early `IR_RET` in Low-ZIR emits a full callee-saved restore epilogue (`add rsp, imm; pop r15; pop r14; pop r13; pop r12; pop rbx; pop rbp; ret` = 16–22 bytes) because `x64_shared_epilogue_stream` (`zed/backend/x64_full/x64_shared_epilogue.zed:398`) is not wired into `pipeline.zed`, and Low-ZIR does not canonicalize multi-exit functions to a single `bb_ret(v_res)` block when `num_rets >= 3` and frame-save count `>= 3`.
- **Impact**: `(908 - 336) = 572` redundant epilogues x ~15 B saved per merged `ret` (18 B epilogue -> 2–5 B `jmp bb_ret`) = **~8.6 KB direct `.text` savings** with zero hot-path overhead.

---

## 3. Ranked Final Low-ZIR Peephole Optimization Specification

The 12 rules below are ranked by combined **(code-size reduction %, runtime speedup %)** across the 20-benchmark corpus. Every rule operates on validated `IrFunc` SSA (`zed/backend/x64_full/ir.zed`) unless explicitly marked as a paired backend handoff, preserves `@cryptosafe` functions verbatim (or under strict constant-time invariants), and fails closed through `ir_validate`.

### Summary Ranking Table

| Rank | ID | Peephole Rule | Est. `.text` Size Reduction | Est. Runtime Speedup | Primary Beneficiaries |
| ---: | --- | --- | ---: | ---: | --- |
| 1 | **P1** | Dominated `IR_INT_CHECKED` & `ZEDBI` Tag/Range Elision | **-10% to -24%** | **+8% to +25%** | `mandelbrot`, `crypto_sha256_blake3`, `lz4_block_codec`, `binary_trees`, `regex_nfa_dfa` |
| 2 | **P2** | Function-Wide `IR_CONST_I64`/`IR_CONST_F64` CSE & Loop Hoisting | **-3% to -6%** | **+4% to +14%** | `mandelbrot`, `fft_radix2`, `json_parse_stream`, `crypto_sha256_blake3`, `nbody` |
| 3 | **P3** | Loop-Invariant Perceus RC Hoisting & Scalar `s1_int_dup/drop` Elision | **-4% to -12%** | **+5% to +20%** | `crypto_sha256_blake3`, `b_tree_ordered_set`, `hashmap_word_counts`, `binary_trees` |
| 4 | **P4** | Identity Phi Edge Stripping (`phi_dst == phi_src`) & Trivial Phi Collapse | **-1.5% to -4%** | **+3% to +10%** | `dbsp_reactive_window`, `json_parse_stream`, `binary_trees`, `graph_dijkstra`, `fannkuch_redux` |
| 5 | **P5** | Single-Use `IR_CMP` -> `IR_SELECT` / `IR_BR_IF` Flag Fusion (Dead `setcc+movzx` Elision) | **-1% to -3%** | **+2% to +6%** | `lz4_block_codec`, `regex_nfa_dfa`, `fft_radix2`, `spectral_norm`, `b_tree_ordered_set` |
| 6 | **P6** | Known-Bits / Demanded-Bits Mask & Shift-Mask Peephole (`and 0xff`, `(x&m)&m`) | **-0.8% to -2.5%** | **+2% to +7%** | `lz4_block_codec`, `json_parse_stream`, `crypto_sha256_blake3`, `regex_nfa_dfa` |
| 7 | **P7** | IEEE-754 Exact `IR_CONST_F64` Constant Folding & `2.0 * x -> x + x` | **-0.5% to -2%** | **+1% to +5%** | `hurwitz_quat_rotate`, `mandelbrot`, `ad_grad_rosenbrock`, `fft_radix2` |
| 8 | **P8** | Multi-Return Epilogue Canonicalization & Cold Slow-Path Tail-Merging | **-2% to -5%** | **+0.5% to +2%** (I-cache) | `json_parse_stream`, `regex_nfa_dfa`, `fannkuch_redux`, `mandelbrot`, `lz4_block_codec` |
| 9 | **P9** | `@approx`-Gated `IR_FMUL + IR_FADD/FSUB -> IR_FMA` Contraction | **-0.5% to -2%** | **+6% to +18%** (FP kernels) | `nbody`, `mandelbrot`, `fft_radix2`, `hurwitz_quat_rotate`, `linalg_dense_matmul` |
| 10 | **P10** | Fresh-Alloc Non-Null / Unique-RC (`rc==1`) Propagation | **-0.5% to -1.5%** | **+1% to +4%** | `lz4_block_codec`, `b_tree_ordered_set`, `graph_dijkstra`, `binary_trees` |
| 11 | **P11** | Integer Strength Reduction (`mul/div/mod` by `2^k` & Const-Div Magic Multiply) | **-0.3% to -1%** | **+2% to +9%** | `linalg_dense_matmul`, `fft_radix2`, `hashmap_word_counts`, `regex_nfa_dfa` |
| 12 | **P12** | Final CFG Cleanup: Fallthrough `IR_JMP`, Branch-to-Branch Threading, `br_if c, L, L`, & Diamond `IR_SELECT` | **-0.5% to -2%** | **+1% to +4%** | `regex_nfa_dfa`, `json_parse_stream`, `lz4_block_codec`, `event_loop_pipeline` |

**Combined Corpus Estimate**: **-22% to -38% `.text` code-size reduction** (saving ~155–265 KB across the 694 KB corpus) and **+12% to +45% runtime speedup** depending on workload class (highest on `mandelbrot`, `lz4_block_codec`, `crypto_sha256_blake3`, `nbody`, and `json_parse_stream`).

---

### Detailed Rule Specifications (`P1`–`P12`)

#### P1. Dominated `IR_INT_CHECKED` & `ZEDBI` Tag/Range Check Elision
- **Before -> After (Low-ZIR)**:
  ```zir
  ; (a) Range-proven non-BigInt & no-overflow op:
  ;     Given range(x) in [-2^30, 2^30], range(y) in [-2^30, 2^30]:
  v = IR_ADD[imm=IR_INT_CHECKED](x, y)       -->  v = IR_ADD[imm=0](x, y)
  v = IR_CMP[CC, imm=IR_INT_CHECKED](x, y)   -->  v = IR_CMP[CC, imm=0](x, y)

  ; (b) ZEDBI tag + 2^40 range guard on range-proven x in [0, 2^40 - 1]:
  v1 = IR_SAR(x, 24)
  v2 = IR_CMP[CC_NE](0x5a45444249, v1)
  v3 = IR_CMP[CC_B](x, 0x10000000000)
  v4 = IR_AND(v2, v3)                        -->  v4 = IR_CONST_I64(1)
  IR_BR_IF(v4, bb_fast, bb_slow)             -->  IR_JMP(bb_fast)

  ; (c) Dominated g_s1_bigint_active check in same block / dominator tree:
  ;     If dominator already executed an IR_INT_CHECKED fast-path AND no intervening
  ;     call can allocate a BigInt (whitelisted pure/string/arr/rc helpers), clear
  ;     redundant g_s1_bigint_active guard bit (emit only OF/ZEDBI-result check if needed).
  ```
- **Soundness / Preconditions**:
  1. For `(a)` and `(b)`, interval analysis must prove both operands cannot hold the `0x5a45444249` BigInt tag (`(v >> 24) != 0x5a45444249`) and the result cannot overflow 64-bit signed arithmetic or collide with the `ZEDBI` sentinel range (`[-2^62, 2^62]` safe window).
  2. For `(c)`, the intervening-call allowlist MUST strictly exclude any user function or runtime helper that can promote an integer to BigInt (`s1_int_*_slow`, unknown indirect calls, arbitrary user callees); only proven BigInt-free runtime helpers (`s1_arr_empty`, `s1_str_concat`, `s1_str_from_codepoint`, `s1_rc_drop`, `s1_box_alloc`, `s1_arr_get*`, `s1_arr_set*`) may be crossed.
  3. `@cryptosafe`: Skip `(b)`/`(c)` if any operand has `secret[v] != 0` (preserve constant-time branch structure).
  4. Valgrind/taint: Eliminating dead `bb_slow` paths must preserve Perceus RC drops on all remaining live exit edges (validated by `ir_validate` + `verify_perceus_ownership`).

#### P2. Function-Wide `IR_CONST_I64` / `IR_CONST_F64` CSE & Preheader Hoisting
- **Before -> After (Low-ZIR)**:
  ```zir
  ; Inside loop body (or same dominator scope):
  v1 = IR_CONST_F64(0x4000000000000000)  ; 2.0
  v2 = IR_CONST_F64(0x4000000000000000)  ; duplicate 2.0
  ...
  -->
  ; Entry or loop preheader (only for constants used >= 2x or inside a loop, capped to
  ; <= 4 hoisted FP constants / <= 3 hoisted large i64 constants per loop to avoid spills):
  v1 = IR_CONST_F64(0x4000000000000000)
  ; replace all uses of v2 with v1; delete v2
  ```
- **Soundness / Preconditions**:
  1. `IR_CONST_F64` equality MUST compare exact 64-bit IEEE-754 bit patterns (`imm`), NEVER floating-point `==`, so `+0.0` (`0x0000000000000000`) and `-0.0` (`0x8000000000000000`) and distinct NaN payloads are NEVER merged.
  2. Register-pressure cap: Do NOT hoist constants across loop boundaries if live XMM count in the loop already exceeds `10` (or GPR live count `> 9`), preventing spill amplification in high-pressure loops like `mandel_pair` or `advance_n`; intra-block / same-loop dedup is always profitable and never increases register pressure.
  3. `@cryptosafe`: Public constants (`secret[v] == 0`) are safe to deduplicate; never merge a `secret[v] == 1` constant with a public one.

#### P3. Loop-Invariant Perceus RC Hoisting & Scalar `s1_int_dup` / `s1_int_drop` Elision
- **Before -> After (Low-ZIR)**:
  ```zir
  ; (a) Balanced loop-invariant retain/release pair:
  ;     v defined outside loop L, never mutated/stored/escaped inside L, and
  ;     every iteration executes exactly one IR_RC_DUP_INLINE(v) dominating one IR_RC_DROP_INLINE(v):
  bb_loop:
    IR_CALL[IR_RC_DUP_INLINE](s1_rc_dup, v)
    ... (read-only uses of v) ...
    IR_CALL[IR_RC_DROP_INLINE](s1_rc_drop, v)
  -->
  bb_loop:
    ... (read-only uses of v; both RC ops deleted!) ...

  ; (b) Scalar-proven s1_int_dup / s1_int_drop elision:
  ;     When P1 proves v is a non-BigInt scalar i64:
  IR_CALL(s1_int_dup, v)   -->  (deleted)
  IR_CALL(s1_int_drop, v)  -->  (deleted)
  ```
- **Soundness / Preconditions**:
  1. For `(a)`, `v` must remain live across the entire loop `L` (at least one external reference keeps `rc >= 1` throughout `L`, so removing the temporary `+1/-1` pair cannot observe `rc == 0` or trigger premature free or false uniqueness `rc == 1` inside a COW operation!).
  2. Specifically, NO COW/uniqueness-observing op (`s1_arr_set*`, `s1_arr_push*`, `s1_map_set*`, `s1_box_take_field`, or any call that may drop `v` and check `rc == 1`) may observe `v` inside `L`!
  3. Valgrind `0/0` guarantee: Every exit edge of `L` must preserve the exact net RC balance (`delta_rc == 0`).

#### P4. Identity Phi Edge Stripping (`phi_dst == phi_src`) & Trivial Phi Collapse
- **Before -> After (Low-ZIR)**:
  ```zir
  ; (a) Trivial phi: all incoming phi_srcs for block_param p are either p itself or one value v:
  p = IR_BLOCK_PARAM  ; incoming edges: [v, p, p]
  --> replace all uses of p with v; remove p from block_params and all predecessor phi_dsts/phi_srcs.

  ; (b) Self-edge omission in parallel-copy lowering (zed/backend/x64_full/par_copy.zed):
  ;     For any edge where phi_src == phi_dst (same vreg/slot), emit 0 moves (no load/store!).
  ```
- **Soundness / Preconditions**:
  1. `v` must strictly dominate the block owning `p` (guaranteed in valid SSA if `v != p` is the unique non-self incoming value).
  2. Never collapse `p` if `secret[p] != secret[v]` (preserve taint lattice invariant in `ir_validate`).

#### P5. Single-Use `IR_CMP` -> `IR_SELECT` / `IR_BR_IF` Flag Fusion (Dead `setcc+movzx` Elision)
- **Before -> After (Low-ZIR + Backend Handoff)**:
  ```zir
  ; Mark single-use IR_CMP whose sole consumer is an immediately adjacent IR_SELECT or IR_BR_IF
  ; in the same basic block with no intervening flag-clobbering op:
  v_c = IR_CMP[CC](a, b)           ; use_count(v_c) == 1, consumer is v_s in same block
  v_s = IR_SELECT(v_c, x, y)       -->  backend emits: cmp a, b; cmovCC dst, x  (NO setcc, NO movzx!)

  ; Also fold redundant boolean double-compare:
  v_c = IR_CMP[CC](a, b)
  v_z = IR_CMP[CC_NE](v_c, 0)      -->  v_z = v_c
  v_n = IR_CMP[CC_E](v_c, 0)       -->  v_n = IR_CMP[invert(CC)](a, b)
  ```
- **Soundness / Preconditions**:
  1. `use_count(v_c) == 1` and zero flag-modifying instructions lie between `v_c` and `v_s` (note: `lea` and `mov` do NOT modify `EFLAGS` on x86-64, whereas `xor reg, reg` DOES — `lower_ops_direct.zed` must preserve `EFLAGS` across operand setup).
  2. For `IR_FCMP`, `invert(CC)` must preserve IEEE-754 NaN unordered semantics (`!(a < b)` is NOT `a >= b` when either operand is NaN!). Restrict `invert(CC)` strictly to integer `IR_CMP`.
  3. `@cryptosafe`: Safe for `IR_SELECT` (stays branchless `cmovCC`); never convert `IR_SELECT` on secret cond into `IR_BR_IF`.

#### P6. Known-Bits / Demanded-Bits Mask & Shift-Mask Peephole
- **Before -> After (Low-ZIR)**:
  ```zir
  ; Track (known_zero, known_one) 64-bit bitmasks forward across block/dominator tree:
  v = IR_AND(x, m)   where (known_zero(x) | m) == ~0   -->  v = x          ; redundant mask (e.g. and 0xff)
  v = IR_AND(IR_AND(x, m1), m2)                        -->  v = IR_AND(x, m1 & m2)
  v = IR_OR(IR_OR(x, m1), m2)                          -->  v = IR_OR(x, m1 | m2)
  v = IR_AND(IR_SHL(x, k), m) where (m & ((1<<k)-1))==0 && (known_zero(x)<<k | m)==~0
                                                       -->  v = IR_SHL(x, k)
  v = IR_XOR(IR_XOR(x, m), m)                          -->  v = x          ; double-not / double-xor
  ```
- **Soundness / Preconditions**:
  1. Shift count `k` must be a compile-time constant in `0..=63` (matching x86-64 masked shift width).
  2. `IR_INT_CHECKED` flag must be `0` on all matched ops (never bypass BigInt overflow/tag checks).
  3. `@cryptosafe`: Fully constant-time and safe when preserving `secret[v]` taint propagation.

#### P7. IEEE-754 Exact `IR_CONST_F64` Constant Folding & `2.0 * x -> x + x`
- **Before -> After (Low-ZIR)**:
  ```zir
  ; (a) Exact IEEE-754 constant folding (round-to-nearest-even):
  IR_FADD/FSUB/FMUL/FDIV(IR_CONST_F64(a), IR_CONST_F64(b))  -->  IR_CONST_F64(ieee754_eval(op, a, b))
  IR_FSQRT(IR_CONST_F64(a))                                 -->  IR_CONST_F64(ieee754_sqrt(a))
  IR_I2F(IR_CONST_I64(n))                                   -->  IR_CONST_F64(f64(n))

  ; (b) Exact strength reduction:
  IR_FMUL(IR_CONST_F64(2.0), x)  or  IR_FMUL(x, 2.0)        -->  IR_FADD(x, x)
  IR_FMUL(IR_CONST_F64(1.0), x)                             -->  x   (only if !is_snan; safe in Zed quiet-NaN model)
  IR_FADD(x, IR_CONST_F64(-0.0))                            -->  x   (exact in RNE; NOT +0.0 because -0.0 + +0.0 = +0.0!)
  ```
- **Soundness / Preconditions**:
  1. Constant folding MUST execute in IEEE-754 round-to-nearest-even (matching host x86-64 MXCSR default) and must NOT fold if division by zero / invalid op would trap under non-default FP exception masks (Zed keeps FP exceptions masked).
  2. NEVER fold `x + 0.0 -> x` (violates `-0.0 + 0.0 == +0.0`), `x * 0.0 -> 0.0` (violates `NaN * 0.0 == NaN`, `Inf * 0.0 == NaN`, `-1.0 * 0.0 == -0.0`), or `x - x -> 0.0` (violates `Inf - Inf == NaN`).
  3. `2.0 * x -> x + x` is bit-for-bit identical in IEEE-754 RNE for all finite, subnormal, `+-0.0`, `+-Inf`, and quiet NaN inputs.

#### P8. Multi-Return Epilogue Canonicalization & Cold Slow-Path Tail-Merging
- **Before -> After (Low-ZIR + `x64_shared_epilogue_stream` wiring)**:
  ```zir
  ; When a function has >= 3 IR_RET sites and callee-saved frame depth >= 3:
  bb_i: ... IR_RET(v_i)
  bb_j: ... IR_RET(v_j)
  -->
  bb_i: ... IR_JMP bb_epilogue(v_i)
  bb_j: ... IR_JMP bb_epilogue(v_j)
  bb_epilogue(v_ret: TY):
    IR_RET(v_ret)
  ; Plus wire x64_shared_epilogue_stream (zed/backend/x64_full/x64_shared_epilogue.zed:398)
  ; into compile_scalar_unit in zed/backend/x64_full/pipeline.zed!
  ```
- **Soundness / Preconditions**:
  1. All merged `IR_RET` sites must share the exact same return type (`TY[#i64]` or `TY[#f64]`; handle `IR_RET_WORD` in a separate 2-param `bb_epilogue_word`).
  2. Preserve `IR_WIPE` secret-stack scrubbing before `IR_JMP bb_epilogue` in `@cryptosafe` functions, or skip epilogue merging when `f.cryptosafe == true`.
  3. Cold panic stubs (`s1_oob_panic`, `s1_div_zero`) with identical arguments/no-return semantics are merged into one shared cold tail block placed after all hot blocks (`ir_opt_cold_layout`).

#### P9. `@approx`-Gated `IR_FMUL + IR_FADD/FSUB -> IR_FMA` Contraction
- **Before -> After (Low-ZIR)**:
  ```zir
  ; ONLY when function has @approx / fp_contract == true AND host_features & TIER_V3_PLUS_MASK != 0:
  v_p = IR_FMUL(a, b)          ; use_count(v_p) == 1 (or profitable even with multi-use if FMA latency wins)
  v_r = IR_FADD(v_p, c)        -->  v_r = IR_FMA(a, b, c)
  ```
- **Soundness / Preconditions**:
  1. **Strictly forbidden under default `-ffp-contract=off` mode**: single-rounding FMA (`fma(a, b, c)`) differs from double-rounding `fadd(fmul(a, b), c)` by up to 0.5 ULP (and can change catastrophic cancellation results). Gate strictly on explicit `@approx` / `allow_approx` policy flag already plumbed into `compile_ir_func_policy(..., ap: bool)` (`zed/backend/x64_full/pipeline.zed:109`).
  2. Require `host_features & TIER_V3_PLUS_MASK != 0` (FMA3 support on x86-64-v3+).

#### P10. Fresh-Allocation Non-Null & Unique-RC (`rc == 1`) Propagation
- **Before -> After (Low-ZIR)**:
  ```zir
  ; Given v = IR_CALL(s1_arr_empty | s1_box_alloc | s1_heap_alloc) with no intervening
  ; alias/dup/escape of v before an inline fast-path check:
  v_nz  = IR_CMP[CC_NE](v, 0)           -->  IR_CONST_I64(1)
  v_rc  = IR_LOAD_I64(v, -16)           -->  IR_CONST_I64(1)
  v_flg = IR_LOAD_I64(v, -8)            -->  IR_CONST_I64(ALLOC_CANON_FLAGS) ; for s1_arr_empty
  ```
- **Soundness / Preconditions**:
  1. Only valid along paths dominated by the allocation site with **zero** intervening `s1_rc_dup(v)`, stores of `v` into escaping memory, or opaque calls taking `v`.
  2. Allocation must be guaranteed non-null (Zed runtime aborts on OOM inside `s1_arr_empty`/`s1_box_alloc`).

#### P11. Integer Algebraic & Constant-Divisor Strength Reduction
- **Before -> After (Low-ZIR)**:
  ```zir
  ; Unchecked i64 (imm == 0):
  IR_ADD(x, 0) | IR_SUB(x, 0) | IR_OR(x, 0) | IR_XOR(x, 0) | IR_SHL(x, 0) | IR_SHR(x, 0) | IR_SAR(x, 0) --> x
  IR_MUL(x, 1) | IR_DIV(x, 1)                                                                           --> x
  IR_MUL(x, 0) | IR_AND(x, 0) | IR_SUB(x, x) | IR_XOR(x, x)                                            --> 0
  IR_MUL(x, 2^k)   (1 <= k <= 63)                                                                       --> IR_SHL(x, k)
  IR_DIV(x, 2^k)   (when range(x) >= 0)                                                                 --> IR_SHR(x, k)
  IR_MOD(x, 2^k)   (when range(x) >= 0)                                                                 --> IR_AND(x, (1<<k) - 1)
  IR_DIV(x, C)     (non-power-of-2 C > 1, range(x) >= 0) --> Granlund-Montgomery magic multiply-high + shift
  ```
- **Soundness / Preconditions**:
  1. Signed `IR_DIV(x, 2^k)` and `IR_MOD(x, 2^k)` CANNOT lower to plain `IR_SAR`/`IR_AND` if `x` may be negative (C/Zed truncates toward zero, whereas arithmetic shift rounds toward `-inf`!). Either require `range(x) >= 0` (from P1 interval facts) or emit the standard bias `(x + ((x >> 63) >>> (64 - k))) >> k`.
  2. Never fire when `imm == IR_INT_CHECKED` (overflow/BigInt promotion semantics must be preserved).

#### P12. Final CFG Peepholes: Fallthrough `IR_JMP`, Branch Threading, `br_if c, L, L`, & Diamond `IR_SELECT`
- **Before -> After (Low-ZIR)**:
  ```zir
  ; (a) Same-target conditional branch:
  IR_BR_IF(c, L1, L1)                      -->  IR_JMP(L1)
  ; (b) Branch-to-empty-jump threading:
  bb_a: IR_BR_IF(c, bb_tramp, bb_b)
  bb_tramp: IR_JMP(bb_target) (no phis)    -->  bb_a: IR_BR_IF(c, bb_target, bb_b)
  ; (c) Small pure diamond -> branchless IR_SELECT (when <= 2 pure scalar ops per arm):
  bb_0: IR_BR_IF(c, bb_t, bb_f)
  bb_t: IR_JMP bb_m(v_t)
  bb_f: IR_JMP bb_m(v_f)
  bb_m(p): ...                             -->  bb_0: p = IR_SELECT(c, v_t, v_f); ...
  ; (d) Fallthrough jump elision in layout order:
  ;     Ensure bb_i's unconditional IR_JMP to bb_{i+1} with 0 phi copies emits 0 bytes!
  ```
- **Soundness / Preconditions**:
  1. Diamond `IR_SELECT` conversion `(c)` requires BOTH arms to be completely side-effect-free and non-trapping (no `IR_DIV`/`IR_MOD`, no loads/stores, no calls, no `IR_INT_CHECKED` ops!).
  2. `@cryptosafe`: `(a)`, `(b)`, `(d)` are safe for public branches; `(c)` is strictly beneficial for constant-time code.

---

## 4. Exact Low-ZIR Pipeline Ordering & Interaction with `w226_01` / `w226_02`

In `zed/selfhost/stage1_driver/compiler.zed:292`, the current pipeline runs:
1. `optimize_workspace_full(all_fns, irs, exts)` (`bp_pipeline_seq()` in `ir_opt_pipeline_beyond_perceus.zed:63`)
2. `v4_optimize_workspace(all_fns, ..., exts)` (`check_infer_v4_ext.zed:356`: BigInt/bounds refinement -> cleanup -> `1.35x` batch inline -> second BigInt/bounds refinement -> `v4_cleanup_dirty_ws`)
3. Backend `compile_ir_func_policy` (`zed/backend/x64_full/pipeline.zed:109`)

### Recommended Insertion Point & Sub-Pass Ordering

Insert a single linear-time **`optimize_final_peephole_fn`** pass at the **very end of `v4_cleanup_dirty_ws` (after all inlining, SROA, loop unrolling, and shared `w226_01`/`w226_02` Low-ZIR primitive lowerings have settled)** and **immediately before `ir_opt_cold_layout`** (step `27`), running in this exact internal order so each sub-rule feeds the next in at most 2 bounded iterations:

1. **Pre-condition (Interaction with `w226_01` & `w226_02` Shared Low-ZIR Primitives)**:
   - Any high-level collection/string/numeric primitives lowered into canonical Low-ZIR abstractions (`w226_01`/`w226_02`, e.g., inline array/slice/string/checked-int/tag operations) expose fresh `IR_CMP`, `IR_AND`, `IR_SHL`, `IR_LOAD_I64`, `IR_INT_CHECKED`, and `IR_RC_*` instructions *after* early high-level passes. Running `optimize_final_peephole_fn` **after** `w226_01`/`w226_02` lowering and `v4_batch_inline_workspace` guarantees every canonicalized primitive gets full range, known-bits, constant-CSE, RC, and flag-fusion cleanup in one pass!
2. **Phase A — Value & Range Simplification (`P7 -> P1 -> P10 -> P6 -> P11 -> P3`)**:
   - `P7` (exact `IR_CONST_F64` folding + `2.0*x -> x+x`) runs first so newly folded constants feed interval analysis.
   - `P1` (interval-driven `IR_INT_CHECKED` & `ZEDBI` elision) + `P10` (fresh-alloc non-null/unique) clear BigInt flags and dead guards, unlocking `P6` (known-bits mask elision), `P11` (unchecked int strength reduction), and `P3` (scalar `s1_int_dup`/`s1_int_drop` & loop-invariant RC elision).
3. **Phase B — CFG, Phi, & Selection Cleanup (`P4 -> P12 -> P9 -> P5`)**:
   - `P4` (trivial phi collapse + identity phi stripping) cleans up edges freed by `P1`/`P10`.
   - `P12` (branch threading, `br_if c, L, L`, small diamond -> `IR_SELECT`) simplifies the CFG.
   - `P9` (`@approx`-gated `IR_FMA` contraction) runs after `P7` and `P12` so all FP chains are exposed.
   - `P5` (single-use `IR_CMP` flag-fusion marking & `cmp(cmp, 0)` folding) runs after `P12` creates new `IR_SELECT` ops.
4. **Phase C — Code-Size & Layout Finalization (`P2 -> P8 -> ir_opt_cold_layout`)**:
   - `P2` (pressure-capped `IR_CONST_I64`/`IR_CONST_F64` CSE & preheader hoisting) deduplicates remaining constants right before register allocation.
   - `P8` (multi-return epilogue canonicalization + cold stub merging) runs right before `ir_opt_cold_layout`, followed by `ir_validate` (fail-closed) and `x64_shared_epilogue_stream` + `par_copy` self-edge skip + `lower_ops_direct` dead-`setcc` elision in `zed/backend/x64_full/`.
