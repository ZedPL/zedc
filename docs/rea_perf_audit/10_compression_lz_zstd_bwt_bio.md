# REA + Ghidra 12.2 Performance & Correctness Audit — Batch 10: Compression (Zstd, Brotli, LZ4, LZMA, BWT) & Bioinformatics

**Scope:** All 21 benchmarks in `benchmarks/c_vs_zed/` covering LZ77/LZ4, Brotli, Zstd (FSE/ANS/Huffman/Optimal Parse), LZMA (BT4 + Range Coding), BWT/SA-IS/FM-Index, and Bioinformatics (Smith-Waterman, Banded Gotoh/KSW2, BWA FM-Align, HMMER Viterbi/Forward-Backward, HMM Baum-Welch).
**Targets Audited:** `x86_64-linux` (GCC 15 `-O3 -march=native` vs pure-Zed `/tmp/stage2_latest` + `/tmp/rt_shim_v13.o`), `aarch64-linux` (Clang `-O3` vs `zed/backend/arm64_full/` & pure-Zed ARM64 `.o`), and `wasm32-wasi` (Clang `-O3` vs `zedc build --target wasm32-wasi` + `wasmtime` & `zed/backend/wasm_full/`).
**Tools:** REA CLI (`rea list-procedures`, `rea decompile`, `rea function`, `rea inspect-with-objdump`) backed by Ghidra 12.2 (`GHIDRA_INSTALL_DIR=/home/luke/opt/ghidra_12.2_PUBLIC`), `perf stat -e instructions:u`, `perf record`, `llvm-objdump`, `wasm-objdump`, `wasm2wat`, `wasmtime`.

---

## 1. Executive Summary

Across the 21 Compression & Bioinformatics benchmarks on `x86_64`:
- **17/21 benchmarks pass exact bit-for-bit output parity** with a geometric mean instruction ratio of **7.06x** vs C99 `-O3` (**6.05x** excluding the **82.65x** `bio_hmm_baum_welch` outlier; median **5.81x**, range **3.82x – 82.65x**).
- **4/21 benchmarks hit P0 compiler miscompilation bugs** in `/tmp/stage2_latest`, proven directly from Ghidra decompilation and disassembly:
  1. **Countdown-loop exit-branch deletion (`ir_opt_int_range_loops.zed:415` + `ir_opt_int_range_guards.zed:393-416`)** corrupts **3 benchmarks**: infinite loops in `bwt_suffix_induced` (`bwt_inverse`) and `bwt_huffman` (`counting_sort_sa`), and silent search corruption (`mapped=0` vs C's `227`) in `bio_bwa_fm_align` (`fm_search`).
  2. **Live Use-After-Free in multi-field `with` (`lower_with.zed:58-93`)** corrupts `comp_lzma_range_bt4` (`rc_shift` calls `s1_rc_drop(%rbx)` on the live in-place-mutated `RangeEnc` struct before writing `e.meta + 256` into freed memory and returning it: `blocks_ok=0`, `comp_bytes=65280` vs C `7397`).
- **Performance collapses into two distinct tiers on x64:**
  - **Tier A — Catastrophic Permanent Flat-to-Trie Trap (9/21 benchmarks, 5.33x – 82.65x):** Spurious `rc == 2` at an array `.set()` call (typically because a pure scalar read like `at0(head, h)` or `at_f(mi1, 804 + i)` is evaluated *after* a consuming `set_at(head, ...)` / `set_f(mi1, ...)`) trips `S1_ARR_AUX_SHARED_COW` (`rt_shim.c:4181-4203`) and **irreversibly converts the flat contiguous buffer into an 8-way pointer-chasing radix trie**. In `bio_hmm_baum_welch` (**82.65x**, `15.34B` vs `185.6M` insns), **75.4%** of all instructions are spent in `s1_arr_get_checked_other` (53.10%), `s1_arr_set_trie_scalar_fast` (17.05%), `s1_arr_get_checked` (3.36%), and `s1_rc_drop_trie_scalar` (1.89%).
  - **Tier B — Flat-Array & Scalar Codegen Bloat (8/21 parity-passing benchmarks, 3.82x – 6.30x):** Even when arrays stay flat and `rc == 1` (e.g., `bio_ksw2_banded_align` 3.82x, `smith_waterman` 4.07x, `comp_zstd_optimal_parse_match` 4.94x, `hmmer_viterbi_profile` 6.30x), hot loops suffer from: (i) a **dead memory load before every flat `[int]` store** (`lower_arr_fast.zed:464-467`), (ii) **small integer constants (`1, 2, -4, 4, 8`) spilled to stack slots** (`regalloc.zed:408-415`), (iii) **12-instruction `cmp; setcc; movzbq; test; mov $0; cmovne` sequences** for `max(a,b)` / `if c { 1 } else { 0 }`, (iv) **blocked inlining** due to 8-block flat-array diamond expansion (`ir_opt_inline.zed:34-36`), (v) **6-instruction `shl; mov; sar; cmp; jne` overflow checks** (`lower_bigint.zed:335-355`), (vi) **un-hoisted struct-field array descriptors & un-CSE'd straight-line `hash4` reads** (`ir_opt_gvn.zed:88-99`, `ir_opt_licm_arr.zed:94-110`), and (vii) **64-bit `i64` storage per byte** preventing 32-bit/64-bit/AVX2 match comparisons.
- **ARM64 (`aarch64-linux`):** Clang `-O3` builds 21/21 benchmarks cleanly using dense `ubfx`, `bfi`, `csel`, `csinc`, `ccmp`, `ldrb`, `ldp`/`stp`, shifted-operand ALU (`eor w, w, w, lsl #13`), and NEON `cmeq`/`stp q0,q0`. Pure-Zed `zedc build --backend pure-zed --target aarch64-linux --emit-obj` currently emits the hardcoded 10-function demo suite (`zed_fn0..zed_fn9`) instead of user source, and direct disassembly (`ev_32b3f6dc3fd64203df34c3c84faafe44a31c7d00da5b276c582248bcf7a88cfa`) + source trace of `zed/backend/arm64_full/` shows every ALU op bounces through `x16`/`x17` (4 insns/op), every FP op bounces through `d29`–`d31` (5 insns/`fmadd`), every branch emits 7 instructions (`cmp; cset; mov; mov; cbz; b; b`), and `ccmp_fuse.zed`/`bitmask_imm.zed`/`neon_slp_ldp.zed`/`peephole_neon.zed` are not wired into `lower.zed`.
- **WASI (`wasm32-wasi`):** Clang `-O3` builds 21/21 `.o` objects cleanly (12–20 `call` sites each). `zedc build --target wasm32-wasi` compiles only **4/21** (17/21 fail the stricter frontend refinement checker on `shr` shift-amount types or `#divByZero`/`#outOfBounds` inference). Of the 4 built `.wasm` binaries, **3/4 (`smith_waterman`, `comp_lz4_hc_hashchain`, `lz4_compress`) trap at runtime (`rc=134`, `unreachable`)** inside the never-freeing bump allocator (`$alloc` hitting 4 GiB) because `$array_set` (`zed/selfhost/codegen/s3_core/wasm_wat_core.zed:264-269`) performs an **unconditional O(N) `memory.copy` full-array clone** on every write. The sole passing WASI binary (`zstd_huff`) takes **5.59s** on `wasmtime` (**1,160x slower than C99 x64**, **186x slower than Zed x64**) due to universal 4-bit tagged integer boxing (`5` `call`s per `i + 1`; **3,081 `call` sites** vs C's **17**).

---

## 2. Full 21-Benchmark Quantitative Matrix (x64, ARM64, WASI)

Measurements on `x86_64` use `perf stat -e instructions:u` at scale `8` (except C99 `bwt_huffman` and `bwt_suffix_induced`, where both scale 1 and scale 8 C counts were verified because Zed hangs infinitely at scale 1).

| # | Benchmark | C99 x64 Insns (s8) | Zed x64 Insns (s8) | x64 Ratio | Parity | Top Zed x64 Hotspots (`perf report`) | C ARM64 `.o` | C WASI `.o` | Zed WASI `.wasm` (`wasmtime 1`) |
|---:|---|---:|---:|---:|:---:|---|---:|---:|---|
| 1 | `comp_brotli_lz77_huff` | 85,055,227 | 491,936,251 | **5.78x** | OK | `best_match` 23.2%, `lz_encode` 17.2%, **`s1_arr_set_trie` 16.3%**, **`s1_arr_get_other` 7.5%**, **`s1_rc_drop_trie` 7.1%** | 15,192 B | 16,152 B | FE-reject (11 diag) |
| 2 | `comp_brotli_lz77_huffman` | 671,842,204 | 5,772,139,298 | **8.59x** | OK | `lz_encode` 20.7%, **`s1_arr_set_trie` 16.8%**, **`s1_rc_drop_trie` 14.3%**, `find_best_match` 9.7% | 15,104 B | 15,208 B | FE-reject (15 diag) |
| 3 | `comp_lz4_hc_hashchain` | 78,120,959 | 489,577,117 | **6.27x** | OK | `lz4hc_compress` 47.2%, `find_best_match` 27.7%, `run_block` 6.0%, `lz4_decode` 4.3% | 11,888 B | 7,519 B | 37,424 B (**TRAP rc=134**) |
| 4 | `comp_lzma_range_bt4` | 202,146,789 | 1,731,776,834 | **8.57x** | **FAIL (UAF)** | `bt4_step` 18.3%, **`s1_arr_get_other` 13.9%**, **`s1_arr_set_trie` 13.5%**, `rd_lit` 6.9%, `s1_drop_push_child` 6.7%, `s1_box_set` 2.7% | 30,592 B | 35,886 B | FE-reject (7 diag) |
| 5 | `comp_zstd_dict_block` | 21,469,150 | 199,794,246 | **9.31x** | OK | `find_match` 23.1%, **`s1_arr_set_trie` 21.8%**, `insert_range` 7.2%, **`s1_arr_get_other` 5.5%**, **`s1_rc_drop_trie` 5.4%** | 16,664 B | 16,719 B | FE-reject (12 diag) |
| 6 | `comp_zstd_huffman_fse` | 253,364,821 | 1,216,495,684 | **4.80x** | OK | `fse_decode_verify` 19.5%, `fse_encode` 19.2%, `huff_decode_verify` 13.7%, `gen_block` 12.1%, `huff_encode` 10.0% | 9,288 B | 9,974 B | FE-reject (14 diag) |
| 7 | `comp_zstd_lz_ans` | 89,816,754 | 478,645,015 | **5.33x** | OK | **`s1_arr_set_trie` 18.4%**, `find_best_match` 14.7%, **`s1_rc_drop_trie` 14.3%**, `lz_encode` 10.8% | 15,328 B | 15,574 B | FE-reject (12 diag) |
| 8 | `comp_zstd_optimal_parse_match` | 135,723,725 | 671,011,157 | **4.94x** | OK | `dp_optimal_parse` 45.2%, `find_matches` 26.5%, `dp_relax` 17.4%, `s1_rc_drop` 2.5% | 14,904 B | 640,211 B | FE-reject (13 diag) |
| 9 | `lz4_block_codec` | 42,290,479 | 440,398,784 | **10.41x** | OK | **`s1_arr_get_other` 20.9%**, `lz4_compress_hc` 17.2%, `find_best_match` 16.8%, **`s1_arr_set_trie` 16.2%**, `xxh32` 8.2% | 12,648 B | 9,844 B | FE-reject (2 diag) |
| 10 | `lz4_compress` | 20,251,215 | 114,287,344 | **5.64x** | OK | `lz4_compress_block` 55.7%, `lz4_decompress_block` 19.8%, `copy_slice` 7.9%, `emit_phrase_rec` 7.4% | 9,512 B | 5,968 B | 30,608 B (**TRAP rc=134**) |
| 11 | `lzma_range` | 38,376,895 | 282,962,842 | **7.37x** | OK | `rc_dlit` 22.6%, `encode_block` 14.2%, `rc_ebit` 13.2%, **`s1_rc_drop_trie` 11.2%**, `find_match` 8.5%, `s1_box_set` 5.6% | 22,232 B | 24,168 B | FE-reject (10 diag) |
| 12 | `zstd_fse_compress` | 33,208,861 | 218,931,475 | **6.59x** | OK | `lz_find_match` 21.5%, **`s1_arr_get_other` 19.5%**, `fnv1a_update` 10.7%, **`s1_arr_set_trie` 10.3%**, `lz_insert_range` 10.1% | 15,736 B | 15,430 B | FE-reject (48 diag) |
| 13 | `zstd_huff` | 102,544,619 | 596,201,053 | **5.81x** | OK | `rc_encode` 36.0%, `rc_decode` 27.4%, `rc_update` 13.6%, `huff_encode` 7.8% | 9,192 B | 9,427 B | 38,365 B (**PASS rc=0, 5.59s**) |
| 14 | `bwt_fm_index` | 118,164,931 | 639,976,022 | **5.42x** | OK | `backward_search` 69.9%, `sa_counting_pass` 11.3%, `sa_rerank` 5.5%, `verify_lf_roundtrip` 4.4% | 6,512 B | 5,246 B | FE-reject (1 diag) |
| 15 | `bwt_huffman` | 54,752,749 | **HANG (INF)** | **INF** | **HANG** | `counting_sort_sa` 68.7%, `s1_arr_get_checked_slow` 23.2%, `s1_arr_get_checked` 8.0% (>8.9B insns in 1.5s) | 13,064 B | 7,962 B | FE-reject (10 diag) |
| 16 | `bwt_suffix_induced` | 158,780,649 | **HANG (INF)** | **INF** | **HANG** | `bwt_inverse` **99.45%** (>5.07B insns in 1.5s) | 14,416 B | 9,272 B | FE-reject (1 diag) |
| 17 | `bio_bwa_fm_align` | 441,653,248 | 232,445,480 | 0.53x* | **FAIL** | `fm_search` 87.2% (returns 0 matches -> skips all SW alignments!) | 9,816 B | 8,265 B | FE-reject (3 diag) |
| 18 | `bio_hmm_baum_welch` | 185,597,217 | 15,339,493,887 | **82.65x** | OK | **`s1_arr_get_other` 53.1%**, **`s1_arr_set_trie` 17.1%**, `estep_xi_step` 11.1%, `backward_pass` 6.0%, `forward_pass` 3.6%, **`s1_arr_get_checked` 3.4%** | 16,368 B | 91,007 B | FE-reject (1 diag) |
| 19 | `bio_ksw2_banded_align` | 606,890,181 | 2,319,999,032 | **3.82x** | OK | `dp_row` **90.92%**, `run_bench` 3.2%, `backtrack` 2.1% | 4,976 B | 4,205 B | FE-reject (1 diag) |
| 20 | `hmmer_viterbi_profile` | 599,513,546 | 3,779,420,011 | **6.30x** | OK | `run_forward` 29.2%, `run_viterbi` 23.9%, `bwd_cell` 17.3%, `logadd` 17.1%, `run_backward` 8.4%, `s1_rc_drop` 3.7% | 9,568 B | 7,637 B | FE-reject (1 diag) |
| 21 | `smith_waterman` | 102,062,254 | 415,388,524 | **4.07x** | OK | `fill_dp_row` **97.30%** | 6,224 B | 4,753 B | 24,684 B (**TRAP rc=134**) |

---

## 3. P0 Compiler Miscompilation Bugs Proven via REA & Ghidra 12.2

### Bug P0-1: Countdown-Loop Exit Check Deleted (`while k >= 0; k' = k - 1`) — Breaks 3 Benchmarks
- **Affected benchmarks:** `bwt_suffix_induced` (hang), `bwt_huffman` (hang), `bio_bwa_fm_align` (silent wrong output: `mapped=0` vs C `227`).
- **REA Evidence:**
  - `bwt_suffix_induced` (`bwt_inverse`): Ghidra decompilation `ev_6009c3a03b8a7bc3e0223208d1dafda261c67a2c9561fbb0e7bdbe5eeba21943` (lines 439–483), Ghidra function dossier `ev_1c358bc9993a65c357742be6ce9bb7ede9b1b51b6cceba07d58e2c8c93a66390`, objdump `ev_0a2d75981e901c0480793b445ba69eb76ea4b341f53824756af93598a8240000`.
    Ghidra literally recovers an exit-free infinite loop for `loop { initial .k = n - 1; ... while k >= 0; k' = k - 1 }`:
    ```c
    do {
      local_d8 = param_3 - 1;
      ...
      param_3 = local_d8;
    } while( true );
    ```
  - `bwt_huffman` (`counting_sort_sa`): objdump `ev_8638467caaa2694253208b57cf5e7371bf9e7e37f7350d30e4eb09d979f5e0d9` (`40da10..40db07`):
    ```asm
      40da10: mov -0x98(%rbp),%r10        ; NO `cmp $0, %r8` / `js` exit check!
      ...
      40dafa: lea -0x1(%r8),%r8           ; i' = i - 1
      40db07: jmp 40da10                  ; unconditional infinite loop!
    ```
    Once `%r8` decrements below `0` (`-1`, `-2`, ...), unsigned bounds checks (`cmp %r8, %rax; jbe 40de0d`) divert every iteration into `s1_arr_get_checked_slow` (23.2% of samples) forever.
  - `bio_bwa_fm_align` (`fm_search`): objdump `ev_107f031094e2b7efcafffcec400e9aa986472eea813d140d30192dcb4d8a3821` (`412690..412693`):
    `while k >= 0 && l < r` loses the `k >= 0` check completely (`cmp %r13, %rbx; jge 41295f` checks ONLY `l < r`). After matching the 14-bp seed down to `k = 0`, the loop runs at `k = -1`, reads out-of-bounds sentinel `0` (`$`), collapses `[l, r)` to empty, and reports `mapped=0 exact_seeds=0`.
- **Exact Compiler Root Cause:** `zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed:414-416` (`refine_iv_down`):
  ```zed
  if sc.ok && sc.ins > 0 && sc.bks > 0 {
      set_fr(st, phi, 1, min(sc.lc, if sc.dm <= 1 then 0 else 0 - sc.dm), sc.hc, 0, 0, 1)
  }
  ```
  When `k` counts down by `sc.dm == 1` under guard `while k >= 0` (`CC[#ge]`), the final body iteration executes with `k == 0`, computes `k' = -1`, and loops back to the header phi with `k == -1`. Line 415 erroneously clamps the phi lower bound to `0` (valid only for strict `k > 0`, never `k >= 0`!), causing `fold_static_cmps` (`zed/selfhost/stage1_driver/ir_opt_int_range_guards.zed:393-416`) to evaluate `eval_static_scmp(CC[#ge], la=0, ha=sc.hc, lb=0, hb=0) == 1` and replace `k >= 0` with `const_i64 1`.
- **Fix:** Pass the guard comparison predicate (`cc`) and lower bound `lv_lo` into `refine_iv_down`: for `CC[#ge]` (`phi >= lv`), the minimum post-step backedge value is `lv_lo - sc.dm` (so `min(sc.lc, lv_lo - sc.dm)`, giving `-1` when `lv_lo == 0, sc.dm == 1`); for `CC[#g]` (`phi > lv`), `lv_lo + 1 - sc.dm`.

### Bug P0-2: Live Use-After-Free in Multi-Field `with` (`rc_shift` in `comp_lzma_range_bt4`)
- **Affected benchmark:** `comp_lzma_range_bt4` (`blocks_ok=0`, `comp_bytes=65280` vs C `7397`, `fnv64` mismatch).
- **REA Evidence:** `comp_lzma_range_bt4` `rc_shift` objdump `ev_53ec1c0cbb8433f3cb3c04b79f3ef72c4d20076435f035adca3a001cdebeac1a` (`412610..41265b`) for `e with { lo = nl, meta = e.meta + 256 }`:
  ```asm
    412610: movq -0x10(%rbx), %rdi        ; rc(e) == 1?
    412614: cmpq $0x1, %rdi
    412618: jne  0x4126bf
    41261e: movq -0x50(%rbp), %rax        ; nl
    412622: movq %rbx, %rsi               ; %rsi = %rbx (in-place update of e.lo)
    412625: movq %rax, (%rbx)             ; e->lo = nl
    412628: movq 0x10(%rbx), %rdi         ; load e->meta from %rbx
    41262c: movq -0x10(%rbx), %r10        ; rc(e) (STILL 1!)
    412630: subq $0x1, %r10               ; rc(e) -> 0!!
    412634: jbe  0x4126ec                 ; CALLS s1_rc_drop(%rbx) -> FREES %rbx + e.out + e.pr!!
    ...
    412657: movq %r9, 0x10(%rsi)          ; WRITES meta+256 TO FREED %rsi AND RETURNS IT!!
  ```
- **Exact Compiler Root Cause:** `zed/selfhost/stage1_driver/lower_with.zed:58-93` (`emit_box_set_fast_scalar`) and `lower_with.zed:452-498` (`step_with_push`). Multi-field `with` lowers updates one field at a time interleaved with RHS evaluation. Field 1 (`lo = nl`) emits an inline `rc == 1` mutation diamond (`IR[#jmp]` -> `own_p` -> `IR[#store_i64]`) returning `out_p = orig_p` without decrementing/transferring `e`'s ownership in `rc_pass.zed`. Field 2's RHS (`e.meta + 256`) then reads `e` again; `rc_pass.zed` sees that read as the last use of `e` and emits `s1_rc_drop(e)`, freeing the box currently aliased by `out_p` (`%rsi`).
- **Fix:** Evaluate all `with` field RHS expressions **before** mutating the receiver struct in `lower_with.zed:452-498` (also required semantically for `e with { a = x, b = e.a }`), and register `emit_box_set_fast_scalar`'s `own_p` edge as an owning transfer in `rc_pass.zed`.

---

## 4. Deep REA + Ghidra 12.2 Forensics of Top 4 Hotspots

### Hotspot 1: `comp_lzma_range_bt4` (8.57x) & `lzma_range` (7.37x)
- **REA Evidence:**
  - Zed x64: `list-procedures` `ev_7fee81cd277813940336d4fec93be60406300ddd073b86fe03b14ea0e67f37c3`; Ghidra `bt4_step` `ev_88c5c05e96f98740850072ef889926427c8b8efdca3364fab58b7fa4692dcf8c` (**1,042 pseudocode lines**); `bt4_step` objdump `ev_c4a24c6165600d014e40a5714f365158cad9f42005958003992596983d2af8b0` (**2,469 asm lines, 1,543 `mov`, 166 `call`** including 71 `s1_int_drop`, 22 `s1_arr_get_checked`, 14 `s1_arr_set_checked_rc`, 12 `s1_rc_drop`); Ghidra `rd_lit` dossier `ev_f218a489394698b734b7801c50d4dd79b03d0e034d9d321965cb64e7968bcd46`; `rc_shift` objdump `ev_53ec1c0cbb8433f3cb3c04b79f3ef72c4d20076435f035adca3a001cdebeac1a` (440 lines).
  - C99 x64: `list-procedures` `ev_21692fe5a726a4125fef7e50395076d14503091afe0ef27cdbcd5d3717bef156`; Ghidra `bt4_step` `ev_d883399236fc26a98a59c99d8e604e9f403547fcaa94fe04f5c56556d9ba584d` (**260 pseudocode lines**, **AVX2 `vpcmpeqd_avx2`**); `bt4_step` objdump `ev_a7fea98144a8752c112c303a9324b9b4e302d2c778e5c707e29396d84ef0f343` (**386 asm lines, 0 `call`s**).
  - C99 ARM64: `list-procedures` `ev_c9e50782b655a56235ea123af219c45d369c9e00b4e6eec9f59611637e466a3f` (uses 55 `ubfx`, 48 `csel`, 37 `ldrb`, 29 `ccmp`, 11 `bfi`, 61 `ldp`, 71 `stp`).
- **Instruction-Level Dissection:**
  1. **>50% of retired instructions in `rt_shim.c` runtime:** `s1_arr_get_checked_other` (13.91%), `s1_arr_set_trie_scalar_fast` (13.45%), `s1_drop_push_child` (6.69%), `s1_arr_push_rc_slow` (3.11%), `s1_box_set` (2.67%), `s1_rc_drop_iter` (2.63%), `s1_rc_drop_trie_scalar` (2.01%), `s1_box_take_field` (1.71%), `s1_rc_drop_zero_nonscalar` (1.59%), `s1_inner_clone_rc` (1.51%).
  2. **Why `rc_shift` always hits `s1_arr_push_rc_slow`:** At `412470..412483` (`ev_53ec1c0cbb8433f3cb3c04b79f3ef72c4d20076435f035adca3a001cdebeac1a`), `rc_shift` increments `rc(e.out)` to `2` instead of field-stealing `e.out`, so at `412537` (`cmp $1, -0x10(%r15); jne 41266d`) **every single emitted byte** misses the inline push fast path and calls `s1_arr_push_rc` -> `s1_arr_push_rc_slow`.
  3. **Duplicate flat-array reads in `rc_bit`:** `comp_lzma_range_bt4.zed:163` writes `(p, bd) = (at0(e.pr, pi), shr(e.rg, 11) * at0(e.pr, pi))` — `rc_bit` (`412aaa..412b12`) executes **two full flat-array check + load sequences** for the identical `at0(e.pr, pi)` because `ir_opt_gvn.zed:88-99` does not GVN `IR[#load_i64]`!
  4. **Match extension scalar vs AVX2:** GCC vectorizes `match_ext` with `vpcmpeqd` (comparing 8 elements/iter), whereas Zed executes 1 element/iter with 2 bounds checks, 2 `is_flat` checks, and 1 `jo` overflow check per byte.

### Hotspot 2: `comp_zstd_optimal_parse_match` (4.94x) & Zstd/Brotli/LZ4 Family (4.80x – 10.41x)
- **REA Evidence:**
  - Zed x64: `list-procedures` `ev_299c33015d4dddfd9cf37202309bc1b88c026115d62a3da917fd12d49fad758e`; Ghidra `dp_relax` `ev_0694512fdf5ef5b0a3dc136fd3055842003ec3fa2f838c528ec6427826d976f3`; Ghidra `find_matches` `ev_fbf9ba721fa99757b8870610758f40f7747fa89dc1d11b20e1bf40f4cd41c299` (**1,154 lines**); objdump `dp_relax` `ev_72127dd467635cefc452f08f52205c8751dbb1d70e412a9c60b11e432624c5db` (**1,585 lines, 1,060 `mov`, 140 `call`**); objdump `dp_optimal_parse` `ev_9567d900157397a6a6ad5300990422c76d840def83276e329e4e04332c9aadfd` (**3,836 lines, 2,268 `mov`, 281 `call`**); objdump `find_matches` `ev_f5df99721961f3314eb8193417e4081a0f39c1ca7119a3d26a1ed90e52399729` (**2,260 lines, 1,320 `mov`, 135 `call`**).
  - C99 x64: Ghidra `find_matches.constprop.0` dossier `ev_f4505240e6df5793d08234d818a731f3365f7fb96387af5485c89fce5ce1316a` (**197 lines**); objdump `find_matches` `ev_0cbc6ffe4ea0f2cbed715793fc97fb15b1f4371e907723901723e8e3481d3c08` (**340 lines, 3 `memset` calls**); objdump `dp_optimal_parse` `ev_acb79e82452ede569a20f7f3276c1811056b38907c54b17682b8af2ed6490c13` (**1,403 lines, `dp_relax` fully inlined, 0 calls in loop**).
  - C99 ARM64: `list-procedures` `ev_708bd26f475274fc9b1459384b852ab32b7e8d4adb05352223fd1481f9c9f9c2`; Ghidra `main` `ev_08d4b433a902080b503d769068f9387a67efad5b91edf9f5743078129c94709a` (44 `csel`, 20 `ubfx`, 91 `stp`, 31 `ldp`).
  - Sibling Compression Evidence: `lz4_block_codec` `find_best_match` `ev_9a3ed38a7af5f853b1568bbc10398553487a81e93d20577f3cb67301abe84c1c` (1,122 lines); `zstd_huff` `rc_encode` `ev_48b3c18ad5415f881c77e1b365f098bcc8e8b0e7deef178eaa997a31bfbd0c7e` (2,318 lines).
- **Instruction-Level Dissection (`dp_relax` = 17.44% + `dp_optimal_parse` = 45.16% + `find_matches` = 26.45%):**
  1. **Un-inlined `dp_relax` + Heap-Boxed 4-Tuple Arguments:** `dp_relax` (`comp_zstd_optimal_parse_match.zed:274`) takes two 4-tuples `m` and `rv` — each call in `dp_optimal_parse` allocates/populates boxed tuples (`s1_box_alloc` × 14 in `dp_optimal_parse`), re-checks `g_s1_bigint_active`, re-unpacks `dp` and `ml_c` headers (`419de9..419e89`), and **stores 9 small constants (`3, 32, 5, 52, 1, 2, 4, 8, 7`) to stack slots `-0x88..-0xe0(%rbp)` at `419e90..419ef5` on every call!**
  2. **Dead Memory Load Before Every Flat `[int]` Store (`41a0a9..41a163`):** All 8 contiguous `dp_set` writes (`b+0..b+7`) execute:
     ```asm
       41a10a: lea (%r12,%rax,8),%r15
       41a10e: mov (%r15),%rax            ; COMPLETELY DEAD LOAD (for stripped s1_int_drop)!
       41a111: mov -0x50(%rbp),%rax       ; OVERWRITTEN ON THE VERY NEXT INSTRUCTION!
       41a115: mov %rax,(%r15)
     ```
     Plus 8 separate `add $k; jo; cmp; jbe; test; je` checks instead of 1 range check `b + 7 < len` + 8 direct `[%r12 + %r14*8 + k*8]` stores!
  3. **Bit-Shift & Multiply Waste:** `shl(ml_extra(mc), 8)` (`41a03b..41a04c`) emits 6 instructions (`mov; shl $8; mov; sar $8; cmp; jne`); `(p + ln) * 8` (`41a06b..41a076`) emits `mov $8, %r14; imul %rsi, %r14; jo` instead of `shl $3`; `ilog2_pos` (`419f50..419f70`) runs a 10-insn/iter scalar loop with `jo` on `b + 1` and uncoalesced phi moves (`%rsi->%r14->%rsi`) instead of a single `bsr`/`lzcnt`.
  4. **Un-CSE'd `hash4(src, pos)` in LZ4/Zstd/Brotli:** In `comp_lz4_hc_hashchain` `find_best_match` (`411eef..411ffc`, 2,092 lines vs C's 182 lines), reading `src[p..p+3]` executes **four back-to-back copies** of `(src != NULL, meta & 0x4000, pos+k <u len, load data_ptr)` plus three 7-instruction `shl/sar/cmp/jne` overflow checks (~85 insns vs C's 17 insns!).

### Hotspot 3: `bwt_suffix_induced` (HANG), `bwt_huffman` (HANG), `bwt_fm_index` (5.42x), `bio_bwa_fm_align` (FAIL)
- **REA Evidence:**
  - `bwt_suffix_induced`: Zed `list-procedures` `ev_05ab908f9218aa2ef30eca80d12c959f387fe3a47823865e9ec2b505c67b56d`, Ghidra `bwt_inverse` `ev_6009c3a03b8a7bc3e0223208d1dafda261c67a2c9561fbb0e7bdbe5eeba21943` (1,006 lines), `bwt_inverse` dossier `ev_1c358bc9993a65c357742be6ce9bb7ede9b1b51b6cceba07d58e2c8c93a66390`, objdump `ev_0a2d75981e901c0480793b445ba69eb76ea4b341f53824756af93598a8240000` (2,022 lines); C ARM64 `list-procedures` `ev_3ce6b7e66661222a09c8f0951d64f84f269bd164a7d31a1d3d6dae5c71e62897` (88 `ldp`, 82 `stp`, 4 NEON `cmeq`).
  - `bwt_fm_index`: `backward_search` objdump `ev_06c63cfb3134fe53a2756e0e29161b9ce3ae7b6777dd022564e709a5330afd4f` (1,016 lines; **69.86%** of runtime).
- **Instruction-Level Dissection (`bwt_fm_index` `backward_search`):**
  At `418673..41869c`, every FM-index query character reloads `fm.c_tab` (`0x8(%rsi)`), `fm.bwt`, and `fm.occ_cp` from the immutable `FmIndex` struct and re-runs the full flat-array guard **inside the loop** (`418677: mov (%r15),%rbx` dereferences `%r15`, then `41867f: test %r15,%r15; je` checks null *after* dereference, then `mov -0x8(%r15); mov $0x4000; test; je; mov 0x10(%r15)`!) because `ir_opt_licm_arr.zed` only hoists parameter-vreg arrays, not loads from loop-invariant immutable struct fields.

### Hotspot 4: `bio_ksw2_banded_align` (3.82x), `smith_waterman` (4.07x), `bio_hmm_baum_welch` (82.65x), `hmmer_viterbi_profile` (6.30x)
- **REA Evidence:**
  - `bio_ksw2_banded_align`: Zed `list-procedures` `ev_10cf731a36ddd9df37aab5f1ac00a51e99702617ef900e6ec9d3fddc47b0bd08`; Ghidra `dp_row` `ev_ba2977ee0feab761f46bcf3a0bb0993df29b45ac4ff9dafef46577d74e268e0d` (**783 lines**); `dp_row` objdump `ev_83db0972a328077c09d0c5f188c7c8b501855e970905b9f0b48c80be86cfd34c` (**1,462 lines, 865 `mov`, 90.92% of runtime**); C x64 `list-procedures` `ev_8f7be3249d1bef8682b19ab61a44c4debf20233c375b08a83fe2f9319028c70e` (uses AVX2 `vmovdqu`/`vpcmpeqd`/`vpaddd` + branchless `cmovgl`/`cmovll`); C ARM64 `list-procedures` `ev_da5677af565737748679312623c0d1aa40fc85d08388d239a6b1a38779cfb530` (17 `csel`, 15 `ubfx`, 5 NEON `cmeq`, 5 `ccmp`, `stp q0,q0`).
  - `smith_waterman`: Zed `list-procedures` `ev_b59424343f28ec1cff1c7d7c4c75c6c911c6e29c937b8dd1fa970cb6a546c727`; `fill_dp_row` objdump `ev_a58bf5a314c96682d76f425358c49673c051cfc5f04c0c00a0e67d865e0d8577` (**1,416 lines, 904 `mov`, 97.30% of runtime**); C ARM64 `list-procedures` `ev_f6b73a174d30e3d9a95dd270b986a894e72b6196734d61a70f190fcc672c4308` (14 `ubfx`, 12 `csel`, 12 `ldp`, 5 `ccmp`).
  - `bio_hmm_baum_welch`: `estep_xi_step` objdump `ev_12c4ec694e7cde2f8e209faedde5e07d7bab231bebc73e5f8be9d5f7e85464af` (426 lines; 6 `s1_arr_get_checked` + 1 `s1_arr_set_checked_rc` calls that all fall into permanent 8-way trie!).
  - `hmmer_viterbi_profile`: `logadd` objdump `ev_ce11c32cafbb8d0a453ab2e647bcbd048c10baf00bf117b96f5c805f2251db63` (355 lines, **17.05% of runtime**); `run_viterbi` objdump `ev_01e30c7b5e92ae7a0c96dd74704dd482dadd3b094b9826a442525654958fb66b` (3,804 lines).
- **Instruction-Level Dissection:**
  1. **Why `bio_hmm_baum_welch` is 82.65x slower (`15.34B` vs `185.6M`):** `bio_hmm_baum_welch.zed:310` executes:
     `mi2 = set_f(set_f(mi1, bidx, at_f(mi1, bidx) + gi), 804 + i, at_f(mi1, 804 + i) + gi);`
     Because `mi1` is still live for the outer argument `at_f(mi1, 804 + i)`, the inner `set_f(mi1, ...)` receives `rc(mi1) == 2`. Since `m.len == 7216 > 512`, on iteration 0 `rt_shim.c:4195` stamps `S1_ARR_AUX_SHARED_COW`; on iteration 1 `rt_shim.c:4181` **permanently converts `m` into an 8-way radix trie (`s1_arr_flat_to_trie`)**, disabling the inline flat-array fast path for all 12 EM iterations × 4 seqs × 256 steps × 144 state pairs!
     **The EXACT same argument-ordering / live-read-across-`set` pattern poisons ALL 9 trie-bound benchmarks:**
     - `bio_hmm_baum_welch.zed:310` (`set_f(set_f(mi1, ...), ..., at_f(mi1, ...))`) -> **82.65x** (75.4% trie)
     - `lz4_block_codec.zed:473-482` (`cr.head`/`cr.prev`/`cr.comp` extracted while `cr` remains live) -> **10.41x** (37.1% trie)
     - `comp_zstd_dict_block.zed:157` (`(set_at(head, hq, q), set_at(prev, q, at0(head, hq)))`) -> **9.31x** (32.8% trie)
     - `comp_brotli_lz77_huffman.zed:187` (`(si(head, h, p), si(prev, ..., at0(head, h)))`) -> **8.59x** (31.1%+ trie)
     - `comp_lzma_range_bt4.zed:164` (`e with { pr = set_at(e.pr, pi, ...) }`) -> **8.57x** (>30% trie)
     - `lzma_range.zed:99-100` (`rc with { pr = si(rc.pr, pidx, ...) }`) -> **7.37x** (16.7% trie/box)
     - `zstd_fse_compress.zed:214` (`(bl, bd, head.set(h, pos), prev.set(..., head[h]))`) -> **6.59x** (29.8% trie)
     - `comp_brotli_lz77_huff.zed:128` (`(si(hd, h, pos), si(pr, ..., at0(hd, h)))`) -> **5.78x** (30.9% trie)
     - `comp_zstd_lz_ans.zed:137` (`(set_at(head, h, pos), set_at(prev, ..., at0(head, h)))`) -> **5.33x** (32.7% trie)
  2. **12-Instruction `max(a,b)` & Constant Spilling in `smith_waterman` (`fill_dp_row`) & `bio_ksw2_banded_align` (`dp_row`):**
     In `fill_dp_row` (`40f6e3..40f70d`, `ev_a58bf5a314c96682d76f425358c49673c051cfc5f04c0c00a0e67d865e0d8577`), a single `e_is_ext = e_ext >= e_open; e_sc = if e_is_ext { e_ext } else { e_open }` emits **12 instructions + 1 stack load + 1 stack store + 1 branch** (including a no-op `mov $0,%eax; cmovne %rdx(const 1),%rax` on an already-0/1 boolean!) instead of `cmp %r13, %r14; cmovl %r13, %r14`.
     In `dp_row` (`40ef90..40f191`, `ev_83db0972a328077c09d0c5f188c7c8b501855e970905b9f0b48c80be86cfd34c`), constants `2`, `-4`, `4`, `8` are spilled to `-0x158..-0x178(%rbp)` and reloaded every cell, alongside 9 stack reloads for `(len, is_flat, data_ptr)` of `hp`, `t`, `fp` and 180 instructions of 6-array flat+uniqueness prologue unpacking on every row because `dp_row` was not inlined into `dp_align`.
  3. **Cold BigInt Path Pollutes Callee-Saved Prologue in `hmmer_viterbi_profile` (`logadd`):**
     `logadd` (`ev_ce11c32cafbb8d0a453ab2e647bcbd048c10baf00bf117b96f5c805f2251db63`) pushes/pops all 6 callee-saved GPRs (`rbp, rbx, r12..r15`) on every call—even though its fast early-return path (`40c9c4..40ca04`) uses **zero** callee-saved registers; `rbx, r12..r15` are only touched inside the cold `g_s1_bigint_active != 0` clone (`40cb41`).

---

## 5. Cross-Architecture Analysis: ARM64 (`aarch64-linux`) & WASI (`wasm32-wasi`)

### 5.1 ARM64 (`zed/backend/arm64_full/` vs Clang `-O3` AArch64)
Clang `-O3` compiles all 21 benchmarks cleanly to compact AArch64 code:
- `bio_ksw2_banded_align` (708 insns total): uses `eor w15, w1, w1, lsl #13` (shifted-operand ALU), `ubfx w15, w1, #5, #2` (1-insn bitfield extract), `str w15, [x10], #0x4` (post-indexed store), `stp q0, q0, [x8]` (256-bit NEON paired clear), `csinc`/`csel` (branchless Gotoh DP), `ccmp` (fused range tests).
- `comp_lzma_range_bt4`: 55 `ubfx`, 48 `csel`, 37 `ldrb`, 29 `ccmp`, 11 `bfi`, 61 `ldp`, 71 `stp`.

By contrast, pure-Zed `arm64_full` (inspected via `zedc build --backend pure-zed --target aarch64-linux --emit-obj`, REA `ev_32b3f6dc3fd64203df34c3c84faafe44a31c7d00da5b276c582248bcf7a88cfa`, plus direct source audit of `zed/backend/arm64_full/`):
1. **Hardcoded `x16`/`x17`/`d29..d31` scratch-register bouncing (`arm64_full/lower_ops.zed:306-346`, `lower_alu.zed:52-120`):** Every integer ALU op emits `mov x16, Rn; mov x17, Rm; op x16, x16, x17; mov Rd, x16` (**4x instruction bloat!**); every `fmadd` emits 3 `fmov` loads + `fmadd d29,d29,d30,d31` + `fmov` store (**5x FP bloat!**).
2. **7-Instruction Compare-and-Branch (`arm64_full/lower_alu.zed:60-66` + `lower_step.zed:243-290`):** Observed directly in `zed_fn1` (`84..a4`): `mov x16, x11; mov x17, x10; cmp x16, x17; cset x16, gt; mov x12, x16; mov x16, x12; cbz x16, +8; b body; b exit` — **9 instructions** for a loop-header branch that is **2 instructions** (`cmp x11, x10; b.le exit`)!
3. **Disconnected Optimization Passes (`arm64_full/lower.zed:1-45`):** `ccmp_fuse.zed`, `bitmask_imm.zed`, `neon_slp_ldp.zed`, `peephole_neon.zed`, `neon_sve_swar.zed`, `fast_rem_bounds.zed`, and `loop_idioms.zed` exist in `arm64_full/` as standalone tested modules but are **never imported or invoked by `lower.zed`**.
4. **Missing 8-bit/32-bit loads (`ldrb`/`ldr w`), shifted-operand ALU, `ubfx`/`bfi`, and `emit-arm64` wiring:** `zedc build --backend pure-zed --target aarch64-linux --emit-obj` currently outputs the 10-function demo suite (`zed_fn0..zed_fn9`) instead of compiling the input `.zed` file, and `zed_fn0` (`0x24..0x4c`) even exhibits a regalloc/if-convert clobber where both `sub` arms write `x11` and `csel x8, x16, x17, lt` selects between `x11` and `x11`.

### 5.2 WASI (`wasm32-wasi` — `zedc` vs Clang `-O3`)
| Benchmark | Zed WASI Size | Zed WAT Lines | Zed `call`s | Zed `memory.copy` | C WASI `.o` Size | C Disasm Lines | C `call`s | Zed Runtime (`wasmtime 1`) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `zstd_huff` | 38,365 B | 17,343 | **3,081** | 13 | 9,427 B | 3,840 | **17** | **5.59s** (vs x64 C `0.0048s` = **1,160x**) |
| `smith_waterman` | 24,684 B | 11,287 | **1,893** | 13 | 4,753 B | 1,123 | **20** | **TRAP rc=134** (`$alloc` 4 GiB OOM) |
| `comp_lz4_hc_hashchain` | 37,424 B | 17,251 | **3,207** | 13 | 7,519 B | 3,168 | **12** | **TRAP rc=134** (`$alloc` 4 GiB OOM) |
| `lz4_compress` | 30,608 B | 14,313 | **2,581** | 13 | 5,968 B | 2,213 | **14** | **TRAP rc=134** (`$alloc` 4 GiB OOM) |

**Exact WASI Root Causes:**
1. **`zed/selfhost/codegen/s3_core/wasm_wat_core.zed:264-269` (`$array_set`) + `:94-103` (`$slice`) + `:26-40` (`$alloc`)** (mirroring `crates/zed-codegen/src/wasm/runtime.wat`): Every `a.set(i, v)` unconditionally calls `$slice(v, 0, len(v), 8)` -> `$seq` -> `$alloc` -> `memory.copy`, cloning the entire array into a never-freeing bump allocator (`global $heap`). In `smith_waterman` (`func[96]` `fill_dp_row`), this turns O(N·M) DP into O(N·M²) time and O(N·M²) leaked linear memory, trapping at `4294967280` (`unreachable`).
2. **`wasm_wat_core.zed:49-60` (`$int`, `$integer`, `$bool`, `$truth`)**: Every scalar integer is 4-bit tagged (`x << 4`) via out-of-line calls (`call 10` / `call 11`). A single `i + 1` in `smith_waterman` `func[96]` emits **5 function calls** (`call 10; call 11; call 11; call 33; call 10`)! `func[96]` alone has **170 `i64` locals, 959 lines, and 235 `call` instructions**.
3. **Disconnected `zed/backend/wasm_full/`:** `zedc build --target wasm32-wasi` still uses the legacy tagged-WAT emitter instead of `zed/backend/wasm_full/lower.zed`. Furthermore, inside `wasm_full/lower.zed:87-88`, `f_opt = if has_bi_fn then f else superopt_zir_func(f)` **disables all superoptimization on any function containing checked integer ops**, and `wasm_full/simd128_lower.zed` is not wired into `lower.zed` (0 SIMD128 instructions emitted).

---

## 6. Master Reverse-Projection Table (Waste Pattern -> Exact Compiler `file:line`)

| ID | Waste Pattern / Bug | Targets | Exact Compiler Source (`file:line`, function) | Observed Impact | Concrete Fix & Est. Savings |
|---|---|---|---|---|---|
| **B1** | **P0 Bug:** Countdown loop `while k >= 0` exit deleted | x64 / all | `zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed:414-416` (`refine_iv_down`) + `ir_opt_int_range_guards.zed:393-416` (`fold_static_cmps`) | **3/21 broken** (`bwt_suffix_induced`, `bwt_huffman` hang; `bio_bwa_fm_align` `mapped=0`) | Compute lower bound `min(sc.lc, lv_lo - sc.dm)` for `CC[#ge]` (keep `lv_lo + 1 - sc.dm` only for `CC[#g]`). Restores 100% parity on 3 benchmarks. |
| **B2** | **P0 Bug:** UAF on multi-field `with` (`rc_shift`) | x64 / all | `zed/selfhost/stage1_driver/lower_with.zed:58-93` (`emit_box_set_fast_scalar`) & `:452-498` (`step_with_push`) | **1/21 broken** (`comp_lzma_range_bt4` `blocks_ok=0`, `comp_bytes=65280` vs `7397`) | Evaluate all `with` RHS expressions before mutating base box; mark `own_p` transfer in `rc_pass.zed`. Restores `comp_lzma_range_bt4` parity. |
| **F1** | Permanent 1-way flat->trie trap + scalar read after consuming `a.set` | x64, ARM64 | `zed/selfhost/stage1_driver/rt_shim.c:4181-4203` (`s1_arr_set_checked_rc_slow`), `:4403-4530` (`s1_arr_set_trie_scalar_fast`); `rc_pass.zed` / `ir_opt_rc_coalesce.zed` | **9/21 benchmarks**, **30%–75%** of insns (**82.65x** in `bio_hmm_baum_welch`, **10.41x** in `lz4_block_codec`, **9.31x** in `comp_zstd_dict_block`) | (a) Hoist pure scalar reads (`at0(a,j)`) before consuming `a.set(i,v)` in tuple/nested-call lowering so `rc == 1` at mutation; (b) raise COW->trie threshold from 2 to 8+ and add `rc == 1` trie->flat re-flattening hysteresis in `rt_shim.c`. **Saves 30%–75% insns (82.65x -> ~4x on `bio_hmm_baum_welch`, 8–10x -> ~4–5x on LZ4/Zstd/Brotli/LZMA).** |
| **F2** | Dead memory load before every flat `[int]` store | x64, ARM64 | `zed/selfhost/stage1_driver/lower_arr_fast.zed:464-467` (`emit_fast_flat_arr_set`) + `ir_opt_int_range_guards.zed:286-298` (strips `s1_int_drop` without DCEing dead `load_i64`) | **100%** of flat `[int]` writes (`dp_relax`, `dp_row`, `fill_dp_row`, `counting_sort_sa`, `rc_bit`) | When `s1_int_drop(old_w)` is stripped (or `old_w` has 0 remaining uses and is a flat-array `load_i64`), delete `old_w` in `compact_ir_func`; coalesce consecutive `b+0..b+7` bounds checks in `dp_set`. **Saves 12%–20% insns on DP/table kernels.** |
| **F3** | Small `i32` constants spilled to stack + 12-insn `select`/`max` bloat | x64 | `zed/backend/x64_full/regalloc.zed:152-163, 408-415` (`compute_imm_only`, `regalloc_fn`), `:198` (`analyze_fused_cmps`), `if_convert.zed:474-489`, `lower_bigint.zed:466-468` | **25%–40%** of inner-loop insns in `smith_waterman` (4.07x), `bio_ksw2_banded_align` (3.82x), `dp_relax` (4.94x) | Never allocate stack spill slots to `fits_i32` constants (always rematerialize `mov $imm, reg` via `gpr_or_remat`); fold `select(bool, 1, 0) -> bool` and `select(bool, 1<<k, 0) -> shl $k`; allow multi-use `cmp` to feed `cmovcc` directly; recognize `min`/`max` (`cmp; cmovl`). **Saves 30%–45% insns in `smith_waterman` & `bio_ksw2_banded_align` (3.8x–4.1x -> ~2.0x–2.3x).** |
| **F4** | Late array-diamond expansion & bigint cloning block inlining & pollute callee-saved prologues | x64, ARM64 | `zed/selfhost/stage1_driver/ir_opt_inline.zed:34-48` (`MAX_CALLEE_OPS=160, MAX_CALLEE_BLKS=18`); `lower_arr_fast.zed:440-496` (8 blks/set); `x64_full/regalloc.zed:445-465` | Blocks inlining of `dp_relax` (17.4%), `logadd` (17.1%), `bwd_cell` (17.3%), `dp_row` (90.9%), `rc_bit`; pushes 6 callee regs on 4-insn `logadd` fast path | Run `ir_opt_inline` **before** expanding flat-array fast-path diamonds & bigint clones (so `dp_relax`/`logadd`/`rc_bit`/`dp_row` are ~20 ops / 3 blocks and inline cleanly, eliminating boxed 4-tuple allocs and per-row 6-array header unpacks); partition cold bigint callee-saved spills out of fast-path prologue. **Saves 25%–40% insns on `comp_zstd_optimal_parse_match`, `hmmer_viterbi_profile`, `bio_ksw2_banded_align`, `lzma_range`.** |
| **F5** | Un-CSE'd straight-line `hash4` reads, un-hoisted struct-field arrays, & 6-insn `shl` overflow checks | x64, ARM64 | `zed/selfhost/stage1_driver/ir_opt_gvn.zed:88-99` (`is_pure_gvn_op`), `ir_opt_licm_arr.zed:94-110`; `x64_full/lower_bigint.zed:250-258, 335-355` | **85 insns** for `hash4` in LZ4/Zstd/Brotli; per-step `fm.c_tab` checks in `bwt_fm_index` (`backward_search` 69.9%); 6-insn `shl` in FSE/range coders | Extend `ir_opt_gvn` + `ir_opt_licm_arr` to CSE immutable array header loads (`meta`/`len`/`data_ptr`) across straight-line blocks and loop-invariant struct fields (`fm.c_tab`); propagate `[0..255]` byte ranges through `ir_opt_int_range` to strip `shl; sar; cmp; jne` on byte shifts; lower `& 0xffffffff` to `mov r32, r32`. **Saves 20%–35% insns on `comp_lz4_hc_hashchain`, `bwt_fm_index`, `zstd_huff`, `comp_zstd_huffman_fse`.** |
| **F6** | Missing packed `[u8]`/`[i32]` buffers, unaligned word loads, & `bsr`/`lzcnt` idiom | x64, ARM64, WASI | `zed/backend/x64_full/loop_idioms.zed:1-120`; `stage1_driver` `[int]` representation (8 B/elem) | **8x** cache footprint on byte streams; 10-insn/iter `ilog2_pos` loop; scalar 1B/iter match extend vs C's AVX2 `vpcmpeqd` | Recognize `while v > 1 { v >>= 1; b += 1 }` -> `bsr`/`lzcnt`/`clz`; add packed byte-buffer (`Bytes`/`[u8]`) fast path with 4B/8B unaligned loads (`hash4` in 3 insns, `xor`+`tzcnt` 8B/iter match extension). **Saves 25%–50% insns on LZ4/Zstd/Brotli/LZMA match finders.** |
| **F7** | ARM64 direct-register ALU/FP, branch fusion, & pass wiring | ARM64 | `zed/backend/arm64_full/lower_ops.zed:306-346`, `lower_alu.zed:52-120`, `lower_step.zed:243-290`, `lower.zed:1-45` | **4x–5x** ALU/FP bloat (`x16`/`x17`/`d29..d31`), **3.5x** branch bloat (7 insns/branch), 0 NEON/`ccmp`/`ubfx` | Emit ALU/FP directly on allocated `Ra` registers (scratch only on spills); fuse `cmp + br_if -> cmp; b.cc` with fallthrough elision; wire `ccmp_fuse`, `bitmask_imm`, `neon_slp_ldp`, `peephole_neon` into `lower.zed`; wire `stage1_driver` -> `arm64_full` ELF64 emission. **Cuts ARM64 code size & dynamic insns by ~3.5x–4.5x.** |
| **F8** | WASI Perceus `rc == 1` in-place `array_set`, unboxed `i64` locals, & `wasm_full` wiring | WASI | `zed/selfhost/codegen/s3_core/wasm_wat_core.zed:26-60, 264-269`; `zed/backend/wasm_full/lower.zed:87-88` | **3/4 WASI benchmarks trap OOM (`rc=134`)**; `zstd_huff` **1,160x** slower than C x64 (`5.59s`) | Wire `stage1_driver` Low-ZIR (unboxed `i64`/`f64`, Perceus `rc == 1` in-place flat array set + freelist allocator) into `zed/backend/wasm_full/`; remove the `if has_bi_fn` superopt bypass at `wasm_full/lower.zed:88`; wire `simd128_lower.zed`. **Fixes 3/4 OOM traps and speeds up WASI by ~100x–500x.** |

---

## 7. Prioritized Top-5 Fix Roadmap (Highest ROI)

1. **Fix P0 Correctness Bugs (`B1` + `B2`):** Patch `ir_opt_int_range_loops.zed:415` (`lv_lo - sc.dm` for `CC[#ge]`) and evaluate all `with` RHS expressions before mutation in `lower_with.zed:452-498`. **Immediately restores 4/21 broken benchmarks (`bwt_suffix_induced`, `bwt_huffman`, `bio_bwa_fm_align`, `comp_lzma_range_bt4`) to 100% parity.**
2. **Eliminate the Permanent Flat-to-Trie Trap (`F1`):** Hoist pure scalar reads before consuming `a.set` in tuple/nested-call lowering (`stage1_driver`) AND add `rc == 1` trie-to-flat re-flattening + higher COW threshold in `rt_shim.c:4181-4203`. **Cuts `bio_hmm_baum_welch` from 82.65x -> ~4x and slashes 30%–45% of instructions across 8 other LZ4/Zstd/Brotli/LZMA benchmarks.**
3. **Inline Before Array-Diamond / BigInt Expansion + Strip Dead Loads Before Flat Stores (`F2` + `F4`):** Run `ir_opt_inline` prior to expanding 8-block flat-array diamonds (`lower_arr_fast.zed:440-496`), DCE dead `old_w = load_i64` (`lower_arr_fast.zed:465`) after `s1_int_drop` stripping, and stop cold bigint slow paths from forcing callee-saved pushes on hot leaf fast paths (`x64_full/regalloc.zed:445-465`). **Saves 25%–45% across Zstd optimal parse, HMMER, KSW2, Smith-Waterman, and LZMA.**
4. **Rematerialize `i32` Constants, Fuse `cmp`/`select`/`max`, and CSE Straight-Line & Struct-Field Array Headers (`F3` + `F5`):** Never spill `fits_i32` constants (`x64_full/regalloc.zed:408-415`), fold `select(bool, 1, 0) -> bool` & `max/min` (`if_convert.zed:474-489`), and CSE immutable `(meta, len, data_ptr)` loads (`ir_opt_gvn.zed:88-99`, `ir_opt_licm_arr.zed:94-110`). **Brings `bio_ksw2_banded_align` (3.82x), `smith_waterman` (4.07x), and `bwt_fm_index` (5.42x) down to ~1.8x–2.5x of GCC `-O3`.**
5. **Fix ARM64 Direct-Register Lowering & WASI Unboxed In-Place Arrays (`F7` + `F8`):** Eliminate `x16`/`x17`/`d29..d31` scratch bounces and 7-insn branches in `arm64_full/{lower_ops,lower_alu,lower_step}.zed` (wiring `ccmp_fuse`/`bitmask_imm`/`neon_slp_ldp` in `lower.zed`), and replace the legacy tagged-value/O(N)-clone WASI emitter (`s3_core/wasm_wat_core.zed`) with unboxed Perceus `rc == 1` `wasm_full` + `superopt` + `simd128_lower`. **Eliminates WASI OOM traps (3/4 benchmarks), delivers ~100x–500x WASI speedup, and cuts ARM64 dynamic instructions ~3.5x–4.5x.**
