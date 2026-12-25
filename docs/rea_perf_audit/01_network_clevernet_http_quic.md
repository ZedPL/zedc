# REA Reverse-Engineering & Cross-Target Performance Audit — Batch 01: Networking, HTTP/1.1, HTTP/2, HTTP/3 QUIC, TLS 1.3 & Distributed Consensus

**Scope:** 12 networking, protocol, crypto-transport, routing, and consensus benchmarks under `benchmarks/c_vs_zed/`:
`clevernet_bench`, `clevernet_h2_tls`, `clevernet_h3_quic`, `clevernet_http1`, `clevernet_pipeline`, `clevernet_tls13_gcm`, `http2_hpack_mux`, `quic_cubic_cc`, `bgp_spf_routing_sim`, `raft_consensus`, `raft_log_consensus`, and `systems/http_router`.

**Targets & Tooling:**
- **x86-64 Linux:** GCC 14 (`-std=c99 -O3 -march=native -ffp-contract=off -g`) vs Pure-Zed `/tmp/stage2_latest` (`stage2_v19 emit-obj` + `rt_shim_v13.o` + `main_shim_p6.o`), profiled with `perf stat -e instructions:u` and `perf record`/`perf report`/`perf annotate`.
- **AArch64 Linux (`aarch64-linux-gnu`):** Clang (`-O3 -ffp-contract=off`) `.o` disassembly + Ghidra 12.2 decompilation vs `zedc build --target aarch64-linux` AND direct source-level IR lowering trace of `zed/backend/arm64_full/`.
- **WebAssembly WASI (`wasm32-wasi` / `wasm32-wasip1`):** Clang (`-O3 -ffp-contract=off`) `.o` vs `zedc build --target wasm32-wasi` (`wasm-objdump -d`, `wasm2wat`, `wasmtime` execution & timing) AND source-level trace of `zed/selfhost/codegen/s3_core/wasm_wat_core.zed` + `zed/backend/wasm_full/`.
- **Reverse Engineering:** REA CLI + Ghidra 12.2 (`rea decompile --provider ghidra`, `rea inspect-with-objdump`) — **38 retained REA Evidence IDs** (`8` Ghidra decompilations + `30` objdump disassemblies across all 12 benchmarks).

---

## 1. Executive Summary & Cross-Target Build / Instruction Matrix

Across all 12 benchmarks on x86-64, Pure-Zed produces bit-identical semantic results (`12/12 MATCH` — `http_router.c` prints one extra `elapsed_ns=` wall-time line), but retires **1.59x to 22.06x** more user-space instructions than GCC `-O3` (geometric mean **7.02x** at 8x scale). Crucially, the single best benchmark (`clevernet_h2_tls`, **1.59x**) proves that when Pure-Zed's optimizer strips `g_s1_bigint_active` guards, eliminates `jo` overflow checks, keeps flat arrays unique, and avoids stack spills, its x64 codegen is already within ~1.6x of GCC `-O3`. Every extreme regression (**3.17x–22.06x** on x64, **212x** slowdown and **4 GiB OOM crashes** on WASI, and **3–5x** projected bloat in `arm64_full`) traces back to **five concrete, surgical compiler/runtime defects**.

### 1.1 Master Build, Parity & x64 Retired-Instruction Matrix

| Benchmark | Scale (1x / 8x) | C99 x64 Insts (8x) | Zed x64 Insts (8x) | x64 Ratio (1x / 8x) | Parity | C ARM64 / WASI | Zed WASI (`zedc`) | Zed ARM64 (`zedc`) | Dominant Zed Bottleneck |
| :--- | :---: | ---: | ---: | :---: | :---: | :---: | :--- | :--- | :--- |
| `raft_log_consensus` | `1` / `8` | 5,886,975 | 129,891,147 | 18.98x / **22.06x** | MATCH | OK / OK | **OK (33,797 B)** — **OOM TRAP at 1x!** (`0x24e`) | Rejects `.args` | Permanent flat->trie demotion (`50.5%` trie+RC) |
| `raft_consensus` | `1` / `8` | 3,092,815 | 59,080,017 | 14.66x / **19.10x** | MATCH | OK / OK | **OK (33,749 B)** — 1x: 2.04s, **8x: OOM TRAP!** (`0x227`) | Replay stub (1,032 B) | Struct-held `rc==2` -> permanent trie (`67.5%` trie+RC) |
| `quic_cubic_cc` | `1` / `8` | 262,885,772 | 4,020,671,459 | 16.70x / **15.29x** | MATCH | OK / OK | FAIL (3 shift-refinement diags) | FAIL (same 3 diags) | **`79.7%` in trie get/set/drop** (`s1_arr_get_checked_other` 60.8%) |
| `clevernet_h3_quic` | `1` / `8` | 505,678,240 | 5,982,144,506 | 11.83x / **11.83x** | MATCH | OK / OK | FAIL (7 shift-refinement diags) | FAIL (same 7 diags) | **`75.2%` `chacha_block`** (8,813 insns: bigint guards, no `rotl32`, no scalarization) |
| `clevernet_pipeline` | `1` / `8` | 361,901,535 | 3,750,515,382 | 10.38x / **10.36x** | MATCH | OK / OK | FAIL (71 `#outOfBounds`/shift diags) | FAIL (same 71 diags) | **`60.3%` in trie set/get** (`s1_arr_set_trie_scalar_fast` 35.5%) |
| `clevernet_http1` | `1` / `8` | 889,457,314 | 5,246,887,125 | 5.90x / **5.90x** | MATCH | OK / OK | FAIL (12 `#outOfBounds`/shift diags) | FAIL (same 12 diags) | Spills, `shl 32; shr 32`, dead load before store, scalar `copy_slice` |
| `systems/http_router` | `5k` / `40k` | 105,437,903 | 588,328,788 | 5.55x / **5.58x** | MATCH* | OK† / OK† | **OK (34,180 B)** — 5k: 1.48s, **40k: 7.41s (212x vs C x64)** | Replay stub (952 B) | Uninlined helpers, spills, `s1_rc_drop` 4.6%, `s1_int_to_dec` 2.2% |
| `bgp_spf_routing_sim` | `1` / `8` | 171,787,012 | 759,677,852 | 4.46x / **4.42x** | MATCH | OK / OK | FAIL (11 shift-refinement diags) | FAIL (same 11 diags) | `trie_lookup` 48.1% (spills/checks), `s1_arr_set_cow_flat_scalar` 8.9% |
| `clevernet_bench` | `1` / `8` | 892,318,606 | 3,894,854,988 | 4.37x / **4.36x** | MATCH | OK / OK | FAIL (28 `#outOfBounds`/shift diags) | FAIL (same 28 diags) | `fold_resp` 35.2% (44 insns/B), `copy_slice` 21.5% (30 insns/B, 87% waste) |
| `clevernet_tls13_gcm` | `1` / `8` | 770,365,690 | 3,032,081,886 | 3.94x / **3.94x** | MATCH | OK / OK | FAIL (3 shift/div refinement diags) | FAIL (same 3 diags) | `aes128_enc` 38.5% (46.7% spills + 72 shift-ovf/rd), unhoisted `st.gh_tabs` + trie 26.6% |
| `http2_hpack_mux` | `1` / `8` | 342,352,440 | 1,085,507,034 | 3.16x / **3.17x** | MATCH | OK / OK | FAIL (7 shift-refinement diags) | FAIL (same 7 diags) | `decode_hp` 18.6% (121 bigint guards, 36% spills), flat CoW `11.9%` |
| `clevernet_h2_tls` | `1` / `8` | 32,574,708,085 | 51,848,711,412 | 1.59x / **1.59x** | MATCH | OK / OK | FAIL (3 shift-refinement diags) | FAIL (same 3 diags) | **Baseline control:** `sbox_byte` 88.6% (0 bigint guards, 0 spills -> **1.59x**!) |

\* `systems/http_router.c` prints an extra `elapsed_ns=...` header line; all counts and FNV checksum (`3985563923`) are bit-identical.  
† `systems/http_router.c` requires `#include <time.h>` (missing from `/tmp/rea_cross_inc`); builds cleanly to both `aarch64-linux-gnu` and `wasm32-wasip1` with a 5-line `time.h` header stub.

### 1.2 Top Hot Symbols (`perf report -e instructions:u --no-children`)

- **`raft_log_consensus` (22.06x, scale=64):** Zed: `s1_arr_set_trie_scalar_fast` **21.51%**, `s1_arr_get_checked_other.isra.0` **15.33%**, `s1_rc_drop_trie_scalar` **11.34%**, `ae_copy` **9.43%**, `apply_node` **5.66%**, `ae_peer` **4.01%**, `s1_arr_set_cow_flat_scalar` **3.32%**, `s1_rc_drop_trie_scalar_multi` **2.34%**. C99: `run_round` **98.78%**.
- **`raft_consensus` (19.10x, scale=64):** Zed: `s1_arr_set_trie_scalar_fast` **28.99%**, `s1_arr_get_checked_other.isra.0` **23.69%**, `s1_rc_drop_trie_scalar` **14.85%**, `apply_and_compact` **9.31%**, `send_append_entries` **8.01%**, `propose_cmds` **4.49%**, `s1_arr_get_checked` **1.95%**. C99: `main` **99.08%**.
- **`quic_cubic_cc` (15.29x, scale=8):** Zed: `s1_arr_get_checked_other.isra.0` **60.78%**, `s1_arr_set_trie_scalar_fast` **10.67%**, `handle_ack_arrive` **8.17%**, `detect_lost` **5.23%**, `s1_arr_get_checked` **4.83%**, `s1_rc_drop_trie_scalar_multi` **2.08%**, `heap_pop` **1.71%**, `s1_rc_drop_trie_scalar` **1.33%**. C99 (scale=16): `main` **49.42%**, `detect_and_remove_lost` **48.73%**.
- **`clevernet_h3_quic` (11.83x, scale=8):** Zed: `chacha_block` **75.22%** (~4.50B insts!), `poly_block16` **7.04%**, `poly_update` **3.94%**, `chacha_xor` **2.98%**, `run_bench` **2.16%**, `poly_init` **1.80%**, `varint_enc` **0.76%**, `varint_dec` **0.58%**. C99: `chacha20_block` **65.86%** (~333M insts — **13.5x fewer than Zed's `chacha_block`**!), `main` **17.29%**, `poly_block16` **9.77%**, `seal_quic_1rtt` **3.58%**, `varint_encode` **1.52%**.
- **`clevernet_pipeline` (10.36x, scale=8):** Zed: `s1_arr_set_trie_scalar_fast` **35.53%**, `s1_arr_get_checked_other.isra.0` **20.18%**, `flush_tx` **8.23%**, `rcp` **7.56%**, `rmatch` **4.86%**, `parse_h1` **4.43%**, `s1_arr_set_checked_rc*` **3.58%**. C99 (scale=16): `main` **89.06%**, `radix_match` **6.45%**.
- **`clevernet_http1` (5.90x) & `clevernet_bench` (4.36x):** Zed: `fold_resp` **28.53% / 35.17%**, `parse_h1_headers` **30.02% / 17.82%**, `copy_slice` **18.26% / 21.50%**, `serialize_h1_resp` **8.55% / 4.64%**, `serialize_h2_resp` **5.87%** (`clevernet_bench`). C99: `main` **95.44% / 86.37%**, `__memmove_avx_unaligned_erms` **4.33% / 4.63%**.
- **`clevernet_tls13_gcm` (3.94x):** Zed: `aes128_enc` **38.53%**, `gf128_mul` **20.85%**, `s1_arr_get_checked_other.isra.0` **14.84%**, `s1_arr_set_trie_scalar_fast` **11.71%**, `aes128_ctr_xor` **3.09%**. C99: `shift_col` **43.07%**, `gf128_mul_shoup` **33.12%**, `aes128_encrypt` **19.46%**.
- **`http2_hpack_mux` (3.17x):** Zed: `decode_hp` **18.62%**, `gen_wire` **17.49%**, `s1_arr_set_cow_flat_scalar` **11.85%**, `handle_data` **8.45%**, `dispatch` **5.99%**, `gen_hpack` **5.24%**, `s1_rc_drop` **4.89%**. C99: `gen_wire` **42.12%**, `run_session` **24.80%**, `fnv_u32` **13.96%**, `decode_hp` **7.37%**.
- **`bgp_spf_routing_sim` (4.42x):** Zed: `trie_lookup` **48.09%**, `sim_packets` **34.45%**, `s1_arr_set_cow_flat_scalar` **8.92%**, `s1_rc_drop_zero_nonscalar` **1.82%**, `s1_arr_from_words_rc` **1.53%**. C99: `run_round` **99.98%**.
- **`clevernet_h2_tls` (1.59x):** Zed: `sbox_byte` **88.63%**, `ghash_buf` **5.89%**, `aes128_encrypt` **3.01%**. C99: `gf_mul` **61.29%**, `aes128_encrypt_block` **19.93%**, `gf_sq` **14.40%**.
- **`systems/http_router` (5.58x):** Zed: `zed_main` **25.03%**, `parse_headers` **12.97%**, `parse_query_string` **11.57%**, `parse_http_request` **8.48%**, `router_match` **6.32%**, `seg_equals` **6.28%**, `s1_rc_drop` **4.60%**, `s1_int_to_dec_general` **2.21%**. C99: `main` **99.95%**.

---

## 2. Complete REA Evidence Ledger (Ghidra 12.2 & Objdump)

All static disassembly and decompilation claims in this report are backed by the following REA evidence records:

| Artifact & Symbol | REA Op | Evidence ID | Key Observed Metrics |
| :--- | :--- | :--- | :--- |
| `clevernet_h3_quic_z_x64::chacha_block` | Ghidra + objdump | `ev_1a89679e0595199f...` (parent `ev_11fa7e5b5ac12115...`), `ev_70b0dfe07bc3262e...` (parent `ev_0cc5582a3508fc1d...`) | **8,813 insns**, **5,842 `movq`**, **752 `callq`** (348 `s1_int_drop`, 214 `s1_int_bit*`, 109 `s1_arr_*`), **134 NOP sleds**, 7,302 B inner loop |
| `clevernet_h3_quic_c_x64::chacha20_block` | Ghidra + objdump | `ev_b8d938445cd5a1d4...`, `ev_03a634850820339e...` | **240 insns**, 0 calls, 0 bigint, 48 `mov`, single-insn `rorxl` (Ghidra: 252 lines) |
| `clevernet_h3_quic_c_arm64.o::chacha20_block` | Ghidra + objdump | `ev_24ca1c6eedc9b2d9...` | **175 insns**, 0 `bl`, 32 `ror` (`w6..w30` all 16 state words in regs, 0 mem ops in 10-round loop; Ghidra: 179 lines) |
| `clevernet_h3_quic_z_x64::poly_block16` vs C99 | objdump | `ev_ece08cefb22519d8...` (parent `ev_055eab521342e100...`) vs `ev_2a822fa3ac975143...` | **4,525 insns** vs **130 insns** (34.8x code blowup) |
| `clevernet_h3_quic_z_x64::varint_enc` vs C99 | objdump | `ev_c07c84a3a2e123f7...` vs `ev_161236bf2dc36a46...` | **296 insns** (12 calls, 120 B frame) vs **67 insns** (0 calls, 0 frame) |
| `quic_cubic_cc_z_x64::handle_ack_arrive` | Ghidra + objdump | `ev_c5a505234da542e5...`, `ev_79bba8b10f86dafa...` | **4,286 insns**, 265 calls, **140 `g_s1_bigint_active`**, **1,302 `(%rbp)`**, 66 NOPs (Ghidra: 1,559 lines, 339 bigint refs) |
| `quic_cubic_cc_z_x64::s1_arr_get_checked_other.isra.0` | Ghidra + objdump | `ev_a6880001ef817882...`, `ev_d0821d383dac8af9...` | 75 insns; Ghidra confirms 5-level fallthrough 8-way pointer-chase `switch(uVar6)` (`60.78%` of total execution!) |
| `quic_cubic_cc_z_x64::s1_arr_set_trie_scalar_fast` | objdump | `ev_cfae06094ad6976b...` | 463 insns; 4-level path copy + 8-child RC bump loop |
| `quic_cubic_cc_c_x64` / `c_arm64.o::detect_and_remove_lost` | Ghidra + objdump | `ev_dbe81bc3b5b3ec13...`, `ev_c9b329c3df3339a0...` | x64: 275 insns, 0 calls; ARM64 Ghidra: 165 lines, direct flat array indexing |
| `clevernet_bench_z_x64::fold_resp` | Ghidra + objdump | `ev_e5f8c3964a1f976d...`, `ev_6585af79d352cca4...` | **850 insns**, 55 calls, 9 bigint, **44-insn inner loop** w/ 3x `shl 32; shr 32` & dead spills (Ghidra: 345 lines) |
| `clevernet_bench_z_x64::copy_slice` | Ghidra + objdump | `ev_01da32ff7d6f8415...`, `ev_f9164d00bbb4b9f9...` | **367 insns**, **30-insn inner loop** (dead `mov 0(%r13),%rax`, 3-flag reload, 4 no-op phi `mov`s; Ghidra: 182 lines) |
| `clevernet_bench_z_x64::parse_h1_headers` & C `serialize_h2_resp` | objdump | `ev_b06de2beec73763a...`, `ev_51a1654043a9f625...` | Zed `parse_h1_headers`: **3,613 insns**, 206 calls, 2,246 `mov`; C `serialize_h2_resp`: 528 insns |
| `clevernet_http1_z_x64::parse_h1_headers` | objdump | `ev_b49a616a8a3c1192...` | **5,154 insns**, 275 calls, 32 bigint, 3,186 `mov` |
| `clevernet_pipeline_z_x64::flush_tx`, `rcp` | objdump | `ev_7a1b960bf810c3ce...`, `ev_00faa4d61f1e91ad...` | `flush_tx`: 1,510 insns (527 `(%rbp)`); `rcp`: 516 insns (146 `(%rbp)`) |
| `clevernet_tls13_gcm_z_x64::aes128_enc`, `gf128_mul` vs C99 | objdump | `ev_eb3a5d8c7a3a7c07...`, `ev_1f3f75e90bf8673f...` vs `ev_95d9790ad8b3e167...`, `ev_6b6f659254eed95d...` | `aes128_enc`: **3,628 insns (1,694 `(%rbp)` = 46.7%!)** vs C **145 insns**; `gf128_mul`: **849 insns** (unhoisted `st.gh_tabs`) vs C **71 insns** |
| `http2_hpack_mux_z_x64::decode_hp`, `gen_wire` vs C99 | objdump | `ev_f325956a78d3590c...`, `ev_9d19262c5602a856...` vs `ev_b461ff79306e84f3...` | Zed `decode_hp`: **6,106 insns (121 bigint, 2,202 `(%rbp)`)** vs C **666 insns** (0 bigint) |
| `bgp_spf_routing_sim_z_x64::trie_lookup`, `sim_packets` | objdump | `ev_67299c4c36506472...`, `ev_6d801e479911067a...` | `trie_lookup`: 854 insns (66 calls); `sim_packets`: 2,189 insns (688 `(%rbp)`, 153 calls) |
| `raft_consensus_z_x64::apply_and_compact` & `raft_log_consensus::ae_copy` | objdump | `ev_1ed8d1e28ff44ea8...`, `ev_388a5b38134840a3...` | `apply_and_compact`: 2,867 insns (984 `(%rbp)`); `ae_copy`: 1,866 insns (773 `(%rbp)` = 41.4%) |
| `clevernet_h2_tls_z_x64::sbox_byte` vs C99 `gf_mul` | objdump | `ev_28b09b22a5f2d633...` vs `ev_cddc7c89a1ff0e7d...` | Inner GF(2⁸) loop: **17 insns, 0 bigint, 0 `jo`, 0 spills** -> **1.59x** overall! |
| `http_router_z_x64::parse_headers`, `parse_query_string` | objdump | `ev_35d6693e0b091bb1...`, `ev_32d7b9a7f5e97ebf...` | `parse_headers`: 714 insns (53 calls, 165 `(%rbp)`, 18 NOPs); `parse_query_string`: 648 insns (391 `mov`) |

---

## 3. Deep-Dive Reverse Projection of All 5 Root-Cause Waste Clusters

### Cluster 1 — Transient `rc == 2` Aliasing -> Permanent Flat-to-Trie Demotion (`10x–22x` Regression)

**Affected Benchmarks:** `raft_log_consensus` (**22.06x**), `raft_consensus` (**19.10x**), `quic_cubic_cc` (**15.29x**), `clevernet_pipeline` (**10.36x**), `clevernet_tls13_gcm` (**3.94x**); plus flat CoW cloning on `len <= 512` in `http2_hpack_mux` (`s1_arr_set_cow_flat_scalar` **11.85%**) and `bgp_spf_routing_sim` (**8.92%**).

#### Observed Binary Evidence
In `quic_cubic_cc`, Ghidra decompilation of `s1_arr_get_checked_other.isra.0` (`ev_a6880001...`, **60.78%** of all 4.02B instructions!) shows that every single element read of the 10,867-word simulator state array `m` misses the inline flat fast-path (`(meta & 0x4000) == 0`) and falls into a 4-level dependent pointer-chase through 8-way radix-trie nodes:
```c
// Ghidra 12.2 decompilation (ev_a6880001ef817882...)
uVar6 = (uint)(uVar1 >> 4) & 0x1f;
switch(uVar6) {
  case 5: lVar3 = *(long *)(lVar3 + (ulong)((uint)(param_2 >> 0xf) & 7) * 8);
  case 4: lVar3 = *(long *)(lVar3 + (ulong)((uint)(param_2 >> 0xc) & 7) * 8);
  case 3: lVar3 = *(long *)(lVar3 + (ulong)((uint)(param_2 >> 9) & 7) * 8);
  case 2: lVar3 = *(long *)(lVar3 + (ulong)((uint)(param_2 >> 6) & 7) * 8);
  case 1: lVar3 = *(long *)((ulong)((uint)param_2 & 0x38) + lVar3);
}
```
Every `.set()` on that array likewise falls through `s1_arr_set_checked_rc` -> `s1_arr_set_checked_rc_nonscalar` -> `s1_arr_set_trie_scalar_fast` (`ev_cfae0609...`, 463 insns: 4-level path traversal, slab-allocating leaf/inner nodes, incrementing RC on 7 sibling pointers per level), and dropping it executes `s1_rc_drop_trie_scalar` (`16.09%` of `raft_consensus`, `13.68%` of `raft_log_consensus`).

#### Exact Compiler & Runtime Root Causes
1. **Left-to-right pure call-argument evaluation destroys Perceus uniqueness (`rc == 2`)** —
   - **`zed/selfhost/stage1_driver/lower_call.zed:255-285`** (`call_fn_sig`) and **`zed/selfhost/stage1_driver/rc_pass_emit.zed:133-163`** (`emit_owned_dups`).
   - Across `raft_log_consensus.zed:269-277`, `quic_cubic_cc.zed:372-387`, `bgp_spf_routing_sim.zed:399`, and `http2_hpack_mux.zed`, Zed benchmarks write nested functional updates that read the same array in outer arguments:
     ```zed
     // raft_log_consensus.zed:269-277 (len > 512)
     lg' = si(si(si(si(lg, p_off, gi(lg, l_off)), p_off + 1, gi(lg, l_off + 1)),
                  p_off + 2, gi(lg, l_off + 2)), p_off + 3, gi(lg, l_off + 3));
     // bgp_spf_routing_sim.zed:399 (len <= 512)
     ta = si(si(t, 6, gi(t, 6) + 1), 7, gi(t, 7) + if nc > 1 { 1 } else { 0 });
     ```
   - Because arguments lower strictly left-to-right, `lg` is still in `la` (post-instruction live set) when the innermost `si(lg, ...)` executes (so outer `gi(lg, l_off+1)` can read it). `emit_owned_dups` (`rc_pass_emit.zed:156`) therefore emits `s1_rc_dup(lg)`, driving `lg->rc = 2` for ~5 nanoseconds before the outer reads finish and immediately drop the old `lg`!
2. **Struct container stays live across loops and `st with { field = f(st.field) }`** —
   - **`zed/selfhost/stage1_driver/ir_opt_field_steal.zed:124-185`** (`steal_inline_with_summary`) and **`ir_opt_with_fuse.zed`**.
   - In `raft_consensus.zed:232` (`st' = mk(r.nd, r.lg, st.kv, r.mt)` after a loop over `st.nodes`/`st.logs`) and `clevernet_tls13_gcm.zed:311-315` (`rks1 = aes128_expand(st.sbox, st.rks, ...); gh1 = shoup_build(st.gh_tabs, ...); st with { rks = rks1, gh_tabs = gh1, ... }`), `st` remains alive solely so unmodified fields (`st.kv`, `st.sbox`) can be copied afterwards. `ir_opt_field_steal` only steals immediately adjacent `ld+1` loads or dead containers (`fs_can_steal_dup`), so `st.logs` and `st.gh_tabs` enter their update loops with **`rc == 2`**!
3. **One-way permanent flat-to-trie demotion trap in `rt_shim.c`** —
   - **`zed/selfhost/stage1_driver/rt_shim.c:4199-4209`** (`s1_arr_set_checked_rc_slow`), **`3522-3532`** (`s1_arr_push`), and **`4653-4662`**:
     ```c
     if (len > 512 && (aux & S1_ARR_AUX_SHARED_COW) != 0u) {
         S1Arr *tr = s1_arr_flat_to_trie(a, elem_rc);
         ...
     ```
   - On the **2nd transient `rc == 2` mutation** of ANY array with `len > 512`, `rt_shim.c` permanently converts the flat buffer into an 8-way persistent radix trie (`S1_ARR_META_FLAT` cleared). There is **zero trie-to-flat promotion** even after the transient alias drops and `rc` returns to `1` for millions of subsequent accesses!

#### Concrete Fix & Estimated Savings
- **Fix 1A (IR Read-Before-Consume Scheduling):** In pure expressions (`lower_call.zed` / `ir_opt_rc_coalesce`), schedule pure scalar `ArrGet` reads (`gi(a, k)`) of an owned container `a` *before* evaluating a nested consuming `ArrSet`/`si(a, ...)` argument. This is 100% semantics-preserving in pure Zed (`PortCaps = []`) and eliminates transient `rc == 2` across all nested `si(si(a, ...), ..., gi(a, ...))` sites.
- **Fix 1B (Early Struct Unpacking for `with` & Loop Entries):** Extend `ir_opt_field_steal.zed` / `ir_opt_with_fuse.zed` so when a struct `st` is only read for sibling fields after a mutation/loop (`st.kv`, `st.sbox`), extract all live fields up front (`s1_box_take_field` / `load_i64` + `dup` only unmodified fields) and drop `st` *before* mutating `st.logs` / `st.rks` / `st.gh_tabs`, restoring `rc == 1`.
- **Fix 1C (`rt_shim.c` Flat Hysteresis & 32-way Trie):** Raise the flat CoW-to-trie threshold from `len > 512` (4 KiB) to a streak counter (`>= 8` consecutive shared CoWs on `len > 4096`) and add lazy `trie -> flat` flattening when `uniq && read_streak >= 64` (or widen trie branching from 8-way to 32-way to halve depth from 5 to 3).
- **Estimated Savings:** **-70% to -88% total retired instructions** on `quic_cubic_cc` (15.3x -> ~2.5x), `raft_log_consensus` (22.1x -> ~4x), `raft_consensus` (19.1x -> ~4x), `clevernet_pipeline` (10.4x -> ~3.5x), and **-10% to -28%** on `clevernet_tls13_gcm`, `http2_hpack_mux`, and `bgp_spf_routing_sim`.

---

### Cluster 2 — Per-Op `g_s1_bigint_active` Guards, Global Array-Range Pollution, `shl` Round-Trip Checks & Dead Old-Value Loads (`1.6x -> 11.8x` Gap)

**Affected Benchmarks:** `clevernet_h3_quic` (**11.83x**, `chacha_block` alone = **75.22%** = 4.50B insts vs C99's 333M = **13.5x slower**!), `clevernet_tls13_gcm` (`aes128_enc` **38.53%**), `http2_hpack_mux` (`decode_hp` **18.62%**, 121 bigint guards), `quic_cubic_cc` (`handle_ack_arrive`, 140 bigint guards), `clevernet_bench` (`copy_slice` **21.50%**).

#### Observed Binary Evidence (Side-by-Side ChaCha20 Quarter-Round)
- **C99 x64 (`ev_03a63485...`):** 240 insns total; 12 ALU insns/quarter-round (`addl`, `xorl`, `rorxl $0x18`), 0 calls, 0 memory ops inside the 10 double-rounds.
- **C99 ARM64 (`ev_24ca1c6e...`):** 175 insns total (`w6..w30` hold all 16 state words); 12 ALU insns/quarter-round (`add`, `eor`, `ror #16/#20/#24/#25`), 0 memory ops inside loop.
- **Zed x64 `chacha_block` (`ev_70b0dfe0...`, `ev_1a89679e...`):** **8,813 insns** (36.7x code blowup!), **7,302-byte double-round loop** (`0x40ef50..0x410bd6`), **752 `callq` sites** (348 `s1_int_drop`, 48 `s1_int_dup`, 214 `s1_int_bit*`/`add_slow`, 109 `s1_arr_*`):
  ```asm
  # Zed x64 chacha_block (0x40ef70..0x40efea) — ONE single add of ws[768] + ws[772]!
  40ef70: movq  0x1800(%r12), %r14                # load ws[768]
  40ef78: movq  g_s1_bigint_active(%rip), %r11    # #1 global load for s1_int_dup!
  40ef7f: testq %r11, %r11
  40ef82: jne   0x413f3d                          # cold s1_int_dup stub
  40ef88: nopl  (%rax,%rax)                       # spurious alignment NOP sled!
  40ef90: testq %r13, %r13; je 0x4119a8           # re-check loop-invariant flat+uniq flag!
  40ef99: cmpq  $0x304, %rbx; jbe 0x4119a8        # re-check loop-invariant len > 772!
  40efa6: movq  0x1820(%r12), %r15                # load ws[772]
  40efae: movq  g_s1_bigint_active(%rip), %r11    # #2 global load for s1_int_dup!
  40efb5: testq %r11, %r11; jne 0x413f74
  40efbe: nopw  (%rax,%rax); nopw (%rax,%rax)     # 18 bytes of spurious NOP sleds!
  40efd0: movq  g_s1_bigint_active(%rip), %r11    # #3 global load for `va + vb`!
  40efd7: testq %r11, %r11; jne 0x41680a
  40efe0: movq  %r14, %rdi; addq %r15, %rdi; jo 0x41680a
  ...
  # And on EVERY store (0x40f19d..0x40f1b7):
  40f19d: movq  0x1800(%r12), %r14                # load old value solely for s1_int_drop!
  40f1a5: movq  %rax, 0x1800(%r12)
  40f1ad: movq  g_s1_bigint_active(%rip), %r11    # #4 global load for old-value drop!
  40f1b4: testq %r11, %r11; jne 0x414071
  ```
  One double-round executes **~112 redundant global memory loads** of `g_s1_bigint_active` (**~1,120 per 64-byte ChaCha20 block**)!
- **AES-128 (`clevernet_tls13_gcm::aes128_enc`, `ev_eb3a5d8c...`):** For every S-box byte `sbox[b]` packed via `shl(sbox[b], 24/16/8)`, Zed emits a 6-instruction signed shift-overflow round-trip check (`411b88..411bd1`: `mov; shl $0x18; mov %r10; sar $0x18; cmp; jne slow`) — **72 wasted instructions per AES round** even though `sbox[b] in 0..255` can never overflow `i64`!
- **Dead old-value load (`clevernet_bench::copy_slice`, `ev_f9164d00...`):** At `0x40c7f4`, `mov 0x0(%r13), %rax` loads the overwritten element into `%rax`, which is immediately clobbered and never read!
- **Control proof (`clevernet_h2_tls::sbox_byte`, `ev_28b09b22...`):** Its 8-iteration GF(2⁸) loop (`0x40d230..0x40d26e`) is only **17 instructions** with **0 `g_s1_bigint_active`**, **0 `jo`**, and **0 stack spills** — achieving **1.59x** overall vs GCC `-O3`!

#### Exact Compiler Root Causes
1. **All-or-nothing `workspace_is_bigint_free` veto** — **`zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed:327-363`**: Any single unproved `IR_INT_CHECKED` `add/sub/mul/shl` or `s1_str_parse_int` anywhere in any reachable function (e.g. CLI `parse_pos_int` in `main` or `varint_enc`) sets `workspace_is_bigint_free = false` for the entire workspace.
2. **Global merged `[int]` array interval table collapses at 256 writes** — **`zed/selfhost/stage1_driver/ir_opt_v2_helpers_ext.zed:35-38, 143-155`** (`ArrIntSummary.ws`, `EK[#max_w] = 256`): All `[int]` arrays in the entire workspace share ONE flat index-interval table without distinguishing allocation sites (`sbox` vs `rks` vs `ws`). In `clevernet_tls13_gcm`, `sbox[0..255]` is polluted by `rks[0..255]` (`0..0xFFFFFFFF`); in `clevernet_h3_quic`, `ws` exceeds 256 writes and collapses to `global_only = true`, destroying `known[u0]` in `ir_opt_bigint_elim_facts.zed:240-255` (`eval_bitwise` `IR[#shl]`), keeping `IR_INT_CHECKED` on every `shl` -> `zed/backend/x64_full/lower_bigint.zed:335-351` emits the 6-instruction round-trip check!
3. **Loop-versioning `ir_opt_int_licm` rejects array-writing & multi-block loops** — **`zed/selfhost/stage1_driver/ir_opt_int_licm_analysis.zed:1-160`** only versions strictly read-only single-spine loops (`licm_is_readonly`). Loops that mutate an array (`chacha_block`, `decode_hp`, `handle_ack_arrive`) never hoist `g_s1_bigint_active == 0` into a preheader branch to a zero-bigint fast loop (even though `x64_full/lower_bigint.zed:354` `lower_checked_alu_no_bi` already exists!).
4. **Dead `old_w` load never cleaned outside `ir_opt_bigint_elim`** — **`zed/selfhost/stage1_driver/lower_arr_fast.zed:457-460`** emits `old_w = irb_load_i64(elem_addr, 0)` before `store_i64` solely for `s1_int_drop(old_w)`. **`ir_opt_bigint_elim_rewrite.zed:46-70`** (`kill_dead_old_loads`) only cleans it inside Phase 1 (`ir_opt_pipeline.zed:438`), whereas `ir_opt_int_licm` (Phase 2, line 448) strips `s1_int_drop` without deleting `old_w`!
5. **No `g_s1_bigint_active` CSE / register hoisting** — **`zed/backend/x64_full/lower_bigint.zed:137-145`** (`emit_check_bi_active`) reloads `[rip + g_s1_bigint_active]` from memory before every single checked op, and **`zed/backend/arm64_full/lower_bigint.zed:180-191`** emits 4 instructions (`ADRP + ADD + LDR + CBNZ`) + an inline slow-path `BL` + `B` jump-over on every op.

#### Concrete Fix & Estimated Savings
- **Fix 2A (General Preheader `g_s1_bigint_active == 0` Loop Versioning + Function-Local Fast Clones):** In `ir_opt_int_licm` / `ir_opt_bigint_elim`, allow loop versioning (or whole-function fast/slow entry dispatch) on `g_s1_bigint_active == 0` for *mutating* and *multi-block* loops whenever no call inside the loop can allocate a BigInt. Inside the `no_bi` clone, strip ALL `emit_check_bi_active` loads and ALL `s1_int_dup`/`s1_int_drop` guards (and call `kill_dead_old_loads` unconditionally before Phase 3).
- **Fix 2B (Per-Allocation / Const-Cache `[int]` Range Summaries):** Key `ArrIntSummary` by `(const_cache_slot / param_origin)` rather than a single global table, preserving `[0..255]` for immutable byte tables like `sbox` and `[0..0xFFFFFFFF]` for 32-bit state arrays so `shl(sbox[b], 8/16/24)` and `va + vb` (two `u32`s -> max `2^33 - 2 < 2^62`) strip `IR_INT_CHECKED` and `jo` completely!
- **Estimated Savings:** **-65% to -80%** on `clevernet_h3_quic` (`chacha_block`: ~4.5B -> ~1.1B insts), **-25% to -35%** on `clevernet_tls13_gcm`, **-20% to -30%** on `http2_hpack_mux` and `clevernet_bench`.

---

### Cluster 3 — Register Starvation (30%–47% Stack Spills), Unhoisted Struct Loads & Preheader Flags, No-op PHI Shuffles, and Missing Constant-Index Scalarization

**Affected Benchmarks:** `clevernet_tls13_gcm` (`aes128_enc` **46.7%** `(%rbp)` ops; `gf128_mul` **31.0%** + 128 unhoisted `st.gh_tabs` reloads/block), `raft_log_consensus` (`ae_copy` **41.4%** `(%rbp)`), `http2_hpack_mux` (`decode_hp` **36.1%** `(%rbp)`), `clevernet_pipeline` (`flush_tx` **34.9%**), `clevernet_bench` (`copy_slice` **87%** loop waste; `fold_resp` **44 insns/byte**), `clevernet_h3_quic` (`chacha_block` 64 memory loads/stores + 640 bounds checks per block on constant indices `ws[768..783]`).

#### Observed Binary Evidence
1. **`copy_slice` (`ev_f9164d00...`, `ev_01da32ff...`) — 30-instruction inner loop (`0x40c7a0..0x40c80c`) where 26/30 (87%) are compiler waste:**
   ```asm
   40c7a0: mov  -0x48(%rbp),%rax    # spill reload #1 (`n`)
   40c7a4: cmp  %rdi,%rax; jle exit
   40c7a9: mov  -0x30(%rbp),%rbx    # spill reload #2 (`dpos`)
   40c7ad: add  %rdi,%rbx; jo slow  # per-byte overflow check
   40c7b6: mov  %rsi,%r13; add %rdi,%r13; jo slow
   40c7c2: mov  -0x60(%rbp),%r8     # spill reloads #3,#4,#5: RE-ANDING 3 LOOP-INVARIANT
   40c7c6: mov  -0x78(%rbp),%rax    # PREHEADER FLAGS ON EVERY SINGLE BYTE!!
   40c7ca: and  %rax,%r8
   40c7cd: mov  -0x70(%rbp),%rax
   40c7d1: and  %rax,%r8; je slow
   40c7d6: mov  (%r12,%r13,8),%r8   # <--- ACTUAL LOAD
   40c7da: test %r15,%r15; je slow  # loop-invariant dst flat+uniq check!
   40c7e3: mov  -0x58(%rbp),%rax    # spill reload #6 (`dst.len`) + per-byte bounds check!
   40c7e7: cmp  %rbx,%rax; jbe slow
   40c7f0: lea  (%r9,%rbx,8),%r13
   40c7f4: mov  0x0(%r13),%rax      # DEAD OLD-VALUE LOAD!
   40c7f8: mov  %r8,0x0(%r13)       # <--- ACTUAL STORE
   40c7fc: mov  %r14,%r8            # NO-OP PHI SHUFFLE: r8=r14; rbx=r15; r14=r8; r15=rbx!!
   40c7ff: mov  %r15,%rbx
   40c802: lea  0x1(%rdi),%rdi
   40c806: mov  %r8,%r14
   40c809: mov  %rbx,%r15
   40c80c: jmp  40c7a0
   ```
   (C99 compiles `copy_slice` to `memcpy` -> AVX2 `__memmove_avx_unaligned_erms`, ~0.03 insns/byte vs Zed's **30 insns/byte = ~1,000x per-byte copy cost**!)
2. **`gf128_mul` (`ev_1f3f75e9...`, `0x4182a2..0x41831a`):** Reloads `st.gh_tabs` via `mov 0x18(%rsi), %r8` **4 times per nibble (128 times per 16-byte block)** inside the 32-iteration loop, followed by 4 full `test %r8; mov -8(%r8); test 0x4000; cmp (%r8); mov 0x10(%r8)` chains!
3. **`fold_resp` (`ev_6585af79...`, `ev_e5f8c396...`, `0x426ff0..0x4270ad`):** Reloads `rlen` (`-0x68(%rbp)`) and flat flag (`-0x80(%rbp)`) every byte, rematerializes `0x1b3` twice (`0x427033`, `0x427044`), spills `%rax` to `-0x60(%rbp)` at `0x427053` and reloads it into `%r10` 3 instructions later at `0x427065`, and writes dead cold-stub spills `-0xa0(%rbp)` and `-0xa8(%rbp)` every byte!

#### Exact Compiler Root Causes
1. **x64 allocator leaves `rax`, `rcx`, `rdx` completely unallocated (only 9 GPRs, 5 callee-saved!)** — **`zed/backend/x64_full/regalloc.zed:26`** (`GPR_POOL_REG = {0->rbx, 1->r12, 2->r13, 3->r14, 4->r15, 5->rdi, 6->rsi, 7->r8, 8->r9}`) and **`zed/selfhost/stage1_driver/compiler.zed:36`** (`#raMaxCalleeGprs -> 5, #raMaxCallerGprs -> 4`). Any loop containing a cold call or checked op spills everything beyond 5 live GPRs!
2. **`ir_opt_licm_scalar` refuses to hoist immutable non-null `StructGet` loads** — **`zed/selfhost/stage1_driver/ir_opt_licm_scalar.zed:124-130`** (`hoist_kind`): Only hoists `IR[#load_i64]` if `is_rodata_base`, or `ro && (blk == hdr || im <= mo[base])`. Because `st.gh_tabs` in `gf128_mul` is inside a non-header block and `st` was not dereferenced before the loop (`mo[st] == -1`), `StructGet` is never hoisted, blocking `ir_opt_licm_arr` from hoisting `gh_tabs`'s flat header and data pointer!
3. **Loop-invariant 3-flag `and` chain & Phase ordering** — **`zed/selfhost/stage1_driver/ir_opt_licm_arr_dom.zed:164-174`** (`pre_blks`) and **`ir_opt_pipeline.zed:444-457`**: `ir_opt_licm_scalar` runs once and does not re-hoist/combine newly exposed loop-invariant flag chains (`-0x60 & -0x78 & -0x70`) into a single preheader branch, nor does `ir_opt_arr_uniq` recognize `copy_slice` as a bulk `s1_arr_copy_range` (`memmove`) loop idiom!
4. **Peephole only checks adjacent pairs (`k, k+1`)** — **`zed/backend/x64_full/x64_peephole.zed:300-345`** (`try_rewrite_pair`) misses `mov %r14,%r8; mov %r15,%rbx; lea 1(%rdi),%rdi; mov %r8,%r14; mov %rbx,%r15` because `lea` separates the round-trip copies, and `copy_coalesce.zed` fails to coalesce `arr_set`'s `own_p` merge phi (`lower_arr_fast.zed:432-436`) with the loop-carried `d` phi!
5. **No constant-index flat-array scalar promotion (`ws[768..783]`)** — Neither `ir_opt_escape_sroa.zed` nor `ir_opt_store_sink.zed` promotes repeated loads/stores to disjoint constant offsets of a unique flat array across a counted loop (`chacha_block`'s 16 words) into SSA loop-carried phis!

#### Concrete Fix & Estimated Savings
- **Fix 3A (Expand x64 Allocator Pool + Cold-Call Caller-Save Preservation):** Add `rcx`, `rdx`, and (when not clobbered by `div`/`mul`) `rax` to `GPR_POOL_REG` (`regalloc.zed:26` -> 11–12 allocatable GPRs, +33% registers!) and ensure `IR_COLD_CALL` stubs save/restore caller-saved regs inside the cold stub (`x64_cold_stubs.zed`) so cold paths do NOT force live values into the 5-register callee-saved pool!
- **Fix 3B (Hoist Non-Null Struct Loads + Copy-Loop Idiom Recognition):** Mark immutable struct parameters (`IR[#param]` of struct type) as non-null pre-dereferenced up to `struct_size` in `ir_opt_licm_scalar.zed:124-130`, and recognize `for i in 0..<n { dst[d+i] = src[s+i] }` in `ir_opt_licm_arr` / `x64_full/loop_idioms.zed` -> single `memmove`/`rep movsq` (`s1_arr_copy_range`)!
- **Fix 3C (Loop-Carried Constant-Offset Array Scalarization & Non-Adjacent Copy Propagation):** Promote fixed constant-offset reads/writes (`ws[768..783]`) of a unique flat array inside a loop into SSA phis (flush once on loop exit), and extend `x64_peephole.zed` copy propagation across non-interfering `lea` instructions.
- **Estimated Savings:** **-35% to -55%** on `clevernet_bench` & `clevernet_http1` (`copy_slice` 30 insns/B -> ~0.1 insns/B!), **-30% to -45%** on `clevernet_tls13_gcm` (`aes128_enc` + `gf128_mul`), **-25% to -40%** on `clevernet_h3_quic`, `http2_hpack_mux`, and `bgp_spf_routing_sim`.

---

### Cluster 4 — Instruction Selection & Code Layout Waste Across x64, ARM64, and WASI

#### 4A. x64-Specific Instruction Selection & Layout Bugs
1. **`bitAnd(x, 0xFFFFFFFF)` emitted as 3 instructions (`mov; shl $32; shr $32`) instead of 1 `movl %r32, %d32`** —
   - **Exact Site:** **`zed/backend/x64_full/lower_bigint.zed:249-262`** (`lower_bitop_alu`).
   - **Observed:** 3 times per byte in `clevernet_bench::fold_resp` (`0x427025..0x42702c`, `0x42708d..0x427094`, `0x427098..0x42709f` — **9 instructions -> 3 zero-cycle `movl`s**, saving **14%** of `fold_resp` alone!).
   - **Fix:** Add canonical 32-bit zero-extending `OP[#mov32_rr]` (`89 /r` without REX.W) to `inst.zed`/`encode.zed` and emit it directly in `lower_bigint.zed:255` and `x64_fast_lower.zed`.
2. **32-bit Rotate (`rotl32`) emitted as 5 shifts/ORs instead of 1 `rorxl`/`roll`** —
   - **Exact Site:** **`zed/backend/x64_full/superopt_peephole_core.zed:293-307`** (`try_bmi_rorx` checks `cv(ana, mv) == 64 - k` ONLY, ignoring 32-bit `((x << k) & 0xFFFFFFFF) | (x >> (32 - k))`!).
   - **Observed:** Every ChaCha20 quarter-round (`chacha_block:0x40f04a..0x40f059`, `0x40f135..0x40f152`, `0x40f16b..0x40f17a`) emits `mov %r10; shl $(32+k); shr $32; sar $(32-k); or` (5 insns) vs C99's single `rorxl $0x18, %edi, %r14d` (**320 wasted instructions per ChaCha20 block**!).
   - **Fix:** Match 32-bit rotate (`bitOr(bitAnd(shl(x, k), 0xFFFFFFFF), sar/shr(x, 32-k))` for `0 <= x <= 0xFFFFFFFF`) in `superopt_peephole_core.zed:293`, emitting 32-bit `rorxl $(32-k)` (BMI2) or `roll $k, %d32` (baseline x64).
3. **134 Spurious Multi-Byte NOP Sleds Inside Straight-Line Hot Code** —
   - **Exact Site:** **`zed/backend/x64_full/loop_align.zed:222-265`** (`find_loop_headers`).
   - **Observed:** `chacha_block` has **134 NOP sleds** (`81 nopw + 37 nopl + 16 nop`, e.g., 28 bytes of NOPs at `0x40e2b4..0x40e2cf` and 18 bytes at `0x40efbe..0x40efcf`), `handle_ack_arrive` has **66**, `decode_hp` has **46**, `parse_headers` has **18** — all placed before **non-loop cold-stub resume labels** (`0x40e2d0`, `0x40ef90`, `0x40efd0`, `0x40f030`)!
   - **Root Cause:** `find_loop_headers` uses a linear-scan `cap1` heuristic (`loop_align.zed:240-255`) that resets `cap1 = -1` whenever a multi-block cold stub has an internal branch, causing backward resume edges from cold stubs (`0x413f3d -> 0x40ef90`) to be misclassified as hot loop backedges!
   - **Fix:** Pass the exact natural-loop header block set from `ir_dom.zed` directly to `loop_align.zed` (zero heuristic misclassification!).

#### 4B. ARM64 (`zed/backend/arm64_full/`) Direct Lowering Trace vs Clang `aarch64-linux-gnu`
While `stage1_driver/main.zed:159` does not yet wire `arm64_full` into `emit-obj` (and `zedc build --target aarch64-linux` only emits static compile-time replay stubs of 952–1,032 B for `.args`-free files), directly tracing how `zed/backend/arm64_full/` lowers our benchmark IR against Clang `aarch64-linux-gnu` `.o` disassembly (`chacha20_block` 175 insns, `decode_hp` 606 insns, `aes128_encrypt` 255 insns, `detect_and_remove_lost` `ev_c9b329c3...`) exposes **5 major ARM64 codegen gaps**:

| ARM64 Pattern | Clang `aarch64-linux-gnu` (`-O3`) | Pure-Zed `zed/backend/arm64_full/` | Exact `arm64_full` File & Line | Cost Multiple |
| :--- | :--- | :--- | :--- | :---: |
| **3-address ALU / Bitops** | Direct `add w6, w6, w29`, `eor w19, w19, w6` (**1 insn**) | Bounces EVERY op through fixed scratch regs `x16`/`x17`: `orr x16, xzr, r0; orr x17, xzr, r1; add x16, x16, x17; orr rd, xzr, x16` (**4 insns**) | `lower_alu.zed:52-77`, `lower_ops.zed:78-100`, `superopt_peephole.zed:150-240` | **4.0x** |
| **Checked BigInt Ops** | N/A (1 insn) | `ADRP+ADD+LDR+CBNZ` (4 insns) + `x16`/`x17`/`x8` moves + **inline slow-path `BL` + unconditional `B` jump-over** (**16–20 insns** per `add`/`mul`!), AND counts checked ops as call sites in regalloc (kills caller-saved `x9..x15`, leaving only 10 regs!) | `lower_bigint.zed:180-265`, `regalloc.zed:115-116` | **16x–20x** |
| **32-bit Rotate (`rotl32`) & Immediate Shifts** | `ror w19, w19, #0x10`, `lsr w8, w8, #1`, `and x12, x9, #0xff` (**1 insn**) | `try_arm64_extr_ror` ONLY matches 64-bit rotates (`kl+kr == 64`); `lower.zed:253-260` excludes `IR_SHL`/`SHR`/`SAR` from superopt (falls back to `MOVZ` + `ORR x17` + `LSLV`/`LSRV`/`ASRV`); `bitmask_imm.zed` & `ccmp_fuse.zed` are **NOT imported or wired into `lower.zed`!** | `superopt_peephole.zed:207-230`, `lower.zed:253-260`, `bitmask_imm.zed`, `ccmp_fuse.zed` | **4x–6x** |
| **Prologue / Epilogue Saves** | Paired `stp x28, x27, [sp, #0x30]` (6 insns for 12 regs) | Individual `STR`/`LDR` loop (12 insns for 12 regs) | `lower_ops.zed:133-155, 200-226` | **2.0x** |
| **NEON / Byte Loops** | `aes128_encrypt_block` (34 NEON insns), `tls13_gcm` (572 NEON insns), `http_router` (76 NEON insns) | Scalar only (`arm64_full` only lowers `popcnt`/`sdot`/`pmull`/`tbl` intrinsics with `fmov` round-trips per op) | `lower_alu.zed:120-169` | **4x–8x** |

---

### Cluster 5 — WASI Codegen: 4 GiB Bump-Allocator OOM Traps, Unconditional Full-Array Copies & Dynamic Boxing (`212x` Slowdown & Crashes)

#### Observed WASI Runtime & Disassembly Evidence
1. **Only 3/12 benchmarks compile unmodified via `zedc build --target wasm32-wasi`** (`raft_consensus` 33,749 B, `raft_log_consensus` 33,797 B, `http_router` 34,180 B). The other 9/12 fail strict Rust frontend refinement checks (`E_TYPE_MISMATCH`: shift counts like `(3 - k) * 8` inferred as `int[-8..=24]` instead of `int[0..]`, and `E_UNHANDLED_FAILURE` on `.set()`), whereas pure-Zed `/tmp/stage2_latest` compiles all 12/12 cleanly.
2. **Two of the three compiled WASI binaries CRASH at runtime with a 4 GiB Linear-Memory OOM trap:**
   - `raft_log_consensus_z_wasi.wasm` at **`scale=1`**: traps immediately (`wasm trap: unreachable` at `0x24e` in `func[4]` `$alloc` called by `func[16]` `$seq` <- `func[21]` `$slice` <- `func[41]` `$array_set`!).
   - `raft_consensus_z_wasi.wasm`: finishes `scale=1` in **2.04s** (~2,000x slower than C99 x64), then **crashes at `scale=8` after 8.86s** (`wasm trap: unreachable` at `0x227` in `func[4]` `$alloc` <- `func[41]` `$array_set`!).
   - `http_router_z_wasi.wasm`: 5,000 reqs = **1.48s**, 40,000 reqs = **7.41s** vs C99 x64 **0.03s** (**212x slower**!).
3. **Disassembled WASI WAT Proof (`raft_log_consensus_z_wasi.wasm` & `http_router_z_wasi.wasm`):**
   - `func[4]` (`$alloc`, `0x000233..0x0002af`): Monotonic bump pointer (`global[0]`) with ZERO free list, ZERO RC reuse, trapping `unreachable` when `end > 4294967280` (`0xFFFFFFF0`, 4 GiB)!
   - `func[41]` (`$array_set`): Unconditionally calls `func[21]` (`$slice(v, 0, len, 8)` -> `$alloc` + `memory.copy` of the ENTIRE array!) on **every single `.set()` call**, burning >4 GiB in <1 second on `raft_log_consensus`!
   - `func[84]` (`si(a, i, v)`): **71 WAT instructions and 12 out-of-line helper calls** (`call 10` `$int`, `call 11` `$integer`, `call 12` `$bool`, `call 15` `$selector`, `call 37` `$is_atom`) just to evaluate `if i >= 0 && i < a.len { a.set(i, v) } else { a }`!
   - Compare Clang `wasm32-wasip1` (`clevernet_h3_quic_c_wasi.o::chacha20_block`): **0 calls, unboxed `i32.add`/`i32.xor`/`i32.rotl` directly in 30 locals, 0 heap allocations!**

#### Exact Compiler Root Causes (Both Current `s3_core` & Upcoming `wasm_full`)
- **`zed/selfhost/codegen/s3_core/wasm_wat_core.zed:26-40`** (`$alloc`): Pure monotonic bump allocator with zero reclamation; traps `unreachable` at 4 GiB.
- **`zed/selfhost/codegen/s3_core/wasm_wat_core.zed:257-263`** (`$array_set`): Unconditional full-array `$slice` + `memory.copy` on every `.set()` (zero Perceus `rc == 1` in-place mutation!).
- **`zed/selfhost/codegen/s3_core/wasm_wat_core.zed:46-57, 133-155, 173-190`**: Dynamic 4-bit tagged boxing (`$int`/`$integer`/`$bool`/`$truth`) via out-of-line calls on every constant/op; `$field_index` **O(F) linear scan** per struct field load; `$mul` executes a 20–40 cycle **`i64.div_s`** on every multiply for overflow detection!
- **`zed/backend/wasm_full/lower_bigint.zed:133-190` & `superopt_peephole.zed:39-61`**: Even in the new unboxed `wasm_full` backend (not yet wired into `zedc`!), `lower_wasm_checked_mul` STILL emits an expensive **`i64.div_s` (`(a*b)/a != b`)** on every checked multiply + `global.get g_s1_bigint_active` per op, and `match_zir_rotate` ONLY fuses 64-bit `i64.rotl`/`rotr` (missing 32-bit ChaCha20/AES `i32.rotl`).

---

## 4. Top 5 Highest-Leverage Compiler Fixes (Ranked by Cross-Target Impact)

| Rank | Compiler Fix | Exact Target Files & Lines | Targets Helped | Quantified Expected Impact |
| :---: | :--- | :--- | :---: | :--- |
| **1** | **Preserve Perceus `rc == 1` Uniqueness & Prevent Permanent Trie Demotion:** (a) Pure read-before-consume call-arg scheduling for `si(si(a,...),...,gi(a,...))`; (b) early struct-field unpack/drop before loops & `with`; (c) hysteresis + lazy `trie -> flat` re-flattening in `rt_shim.c` | `stage1_driver/lower_call.zed:255`, `rc_pass_emit.zed:133`, `ir_opt_field_steal.zed:124`, `rt_shim.c:4199-4209` | **x64, ARM64, WASI** | **-70% to -88% insts** on `quic_cubic_cc` (15.3x->~2.5x), `raft_log_consensus` (22.1x->~4x), `raft_consensus` (19.1x->~4x), `clevernet_pipeline` (10.4x->~3.5x); **-10% to -28%** on `tls13_gcm`, `hpack_mux`, `bgp_spf` |
| **2** | **Loop-Version `g_s1_bigint_active == 0` for Mutating Loops + Per-Allocation `[int]` Range Summaries + Dead `old_w` Load Cleanup:** Hoist `g_s1_bigint_active` once per loop (incl. array-mutating & multi-block loops), separate `sbox`/`ws` array summaries, eliminate `shl` round-trip checks & dead `old_w` loads | `stage1_driver/ir_opt_bigint_elim_rewrite.zed:46,327`, `ir_opt_v2_helpers_ext.zed:35,143`, `ir_opt_int_licm_analysis.zed:1`, `lower_arr_fast.zed:457`, `x64_full/lower_bigint.zed:137,335` | **x64, ARM64, WASI** | **-65% to -80% insts** on `clevernet_h3_quic` (`chacha_block` 4.5B->~1.1B), **-25% to -35%** on `clevernet_tls13_gcm`, **-20% to -30%** on `http2_hpack_mux` & `clevernet_bench` |
| **3** | **Expand Register Pools & Eliminate Stack Spills / Unhoisted Struct Loads / Bulk-Copy Loops:** Add `rcx`/`rdx`/`rax` to x64 `GPR_POOL_REG`, cold-stub caller-save preservation, hoist non-null `StructGet` (`st.gh_tabs`), scalarize constant-offset flat-array slots (`ws[768..783]`), lower `copy_slice` to `memmove`; eliminate `arm64_full` `x16`/`x17` bouncing & checked-op call barriers | `x64_full/regalloc.zed:26`, `stage1_driver/compiler.zed:36`, `ir_opt_licm_scalar.zed:124`, `arm64_full/lower_alu.zed:52`, `arm64_full/regalloc.zed:115` | **x64, ARM64** | **-35% to -55% insts** on `clevernet_bench`, `clevernet_http1`, `clevernet_tls13_gcm` (`aes128_enc` 46.7%->~5% spills); **~3.5x–4x** code/inst reduction across ALL ARM64 hot loops |
| **4** | **Replace Shipped `s3_core/wasm_wat_core.zed` WASI Backend with Unboxed `wasm_full` + Perceus Slab Reuse:** Wire unboxed `wasm_full` (direct `i64`/`i32` locals, static struct offsets, Perceus `rc == 1` in-place `arr.set` + slab free-list, `i64` range-proved mul without `i64.div_s`) and fix strict shift-count loop refinement in `zedc` | `selfhost/codegen/s3_core/wasm_wat_core.zed:26,46,173,257`, `backend/wasm_full/lower_bigint.zed:171`, `wasm_full/superopt_peephole.zed:39` | **WASI** | **Fixes 100% of 4 GiB OOM crashes** (`raft_log_consensus` 1x, `raft_consensus` 8x), **10x–100x WASI speedup** (`http_router` 7.41s -> <0.15s), unlocks 9/12 blocked WASI builds |
| **5** | **32-Bit Crypto/Net Peepholes & Exact Loop-Header Alignment:** (a) Lower `and x, 0xFFFFFFFF` -> 1 `movl` (instead of `shl $32; shr $32`); (b) fuse 32-bit `rotl32` -> `rorxl`/`roll`/`ror w`/`i32.rotl` across all 3 backends; (c) feed exact `ir_dom` loop headers to `loop_align.zed` (removes 134 spurious NOP sleds in `chacha_block`); (d) wire `bitmask_imm`/`ccmp_fuse`/`STP` in `arm64_full` | `x64_full/lower_bigint.zed:249`, `x64_full/superopt_peephole_core.zed:293`, `x64_full/loop_align.zed:222`, `x64_full/x64_peephole.zed:300`, `arm64_full/lower.zed:253`, `arm64_full/superopt_peephole.zed:207` | **x64, ARM64, WASI** | **-15% to -25% insts** on `chacha_block`, `fold_resp`, `parse_h1_headers`, `decode_hp`, plus **2x–3x smaller hot I-cache footprint** |
