# Audit Report: `libzed` ML, Tensor & AD Modules (`w223_08_libzed_audit_ml_tensor_ad`)

- **Audit Target**: `ZedPL/libzed` directories `src/ml/`, `src/ml_ext/`, `src/ml_unified/`, and `src/tensor/`
- **`libzed` Commit**: `406dda991c5f037c3546b7e60be1d6ab21d0787d`
- **`zedc` Base Commit**: `e66c5a81214c2c67079b8cd8c747d0f20b8186ee`
- **Compiler Binary**: `s1_v25` (`zed-stage1 0.9.0`, pure-zed `x86_64-linux-elf64`)
- **Audit Scope**:
  1. Exhaustive `s1_v25 check` pass/fail/warning sweep across all 96 `.zed` files (66 production modules, 30 test suites).
  2. Shape/bounds safety, integer overflow, untrusted wire-parser / OOM DoS, numeric/NaN/Inf handling, and AD fidelity audit.
  3. Perceus reference-counting (RC) churn hotspots (`RC >= 2` aliasing defeating `RC == 1` in-place reuse, hot-loop `.push` reallocations, redundant validations/copies).

---

## 1. `s1_v25 check` Sweep Results

Every `.zed` file across the four target directories was checked with `s1_v25 check <file>` (with `ZED_S1_VERIFY_LIVE_ZERO` unset).

| Directory | Total Files | Prod Files | Test Files | `s1_v25` Pass | `s1_v25` Fail | Files w/ Warnings | Warning Diagnostics |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/ml/` | 29 | 22 | 7 | **29** | **0** | 4 (tests only) | 11 (`W_UNCALLED_TEST_FN`) |
| `src/ml_ext/` | 15 | 9 | 6 | **15** | **0** | 4 (tests only) | 9 (`W_UNCALLED_TEST_FN`) |
| `src/ml_unified/` | 23 | 18 | 5 | **23** | **0** | 3 (tests only) | 10 (`W_UNCALLED_TEST_FN`) |
| `src/tensor/` | 29 | 17 | 12 | **29** | **0** | 7 (tests only) | 19 (`W_UNCALLED_TEST_FN`) |
| **Total** | **96** | **66** | **30** | **96** | **0** | **18** | **49** |

- **Pass rate**: **96 / 96 (100.0%)**, **0 failures**.
- **Production modules**: **66 / 66 pass with 0 warnings and 0 errors**.
- **Test warnings**: All 49 diagnostics are `W_UNCALLED_TEST_FN` (zero-arg `test_*() -> bool` functions discovered implicitly by `zedc test` rather than wrapped in explicit `test "..." { ... }` blocks) across 18 test files:
  - `src/ml/tests/`: `jax_tests.zed` (3), `sklearn_tests.zed` (4), `torch_tests.zed` (2), `transformer_tests.zed` (2)
  - `src/ml_ext/tests/`: `bench_pmu_cov_tests.zed` (1), `ml_ext_ast_cov_tests.zed` (3), `ml_ext_gguf_cov_tests.zed` (3), `ml_ext_llama_cov_tests.zed` (2)
  - `src/ml_unified/tests/`: `drivers_mod_cov_tests.zed` (3), `sklearn_cov_tests.zed` (4), `xgb_nn_cov_tests.zed` (3)
  - `src/tensor/tests/`: `bench_pmu_tests.zed` (1), `core_ops_extra_tests.zed` (3), `decomp_ad_bench_tests.zed` (2), `linalg_qr_eigen_extra_tests.zed` (3), `lowbit_dlpack_extra_tests.zed` (2), `quant_float_tests.zed` (4), `tensor_ast_cov_tests.zed` (4)

---

## 2. Shape/Bounds Safety, Integer Overflow & Untrusted-Input Security Findings

### HIGH Severity

#### H1. GGUF v3 Wire Parser: Quantized Block Truncation, Alignment Type/Overflow & Unbounded Counts
- **Files**: `src/ml_ext/gguf.zed:94-99, 210-213, 224-226, 293-325, 338`; `src/ml_ext/gguf_kv.zed:238-254`
- **Details**:
  1. **Block-alignment truncation (`src/ml_ext/gguf.zed:97-99, 212-213`)**: `ggml_tensor_nbytes` computes quantized byte size as `nelems div block_elems * block_bytes` (`32` for `Q4_0`/`Q8_0`, `256` for `Q4_K`) without checking `nelems mod block_elems == 0` (or `dims[0] mod block_elems == 0`). For `Q4_0` with `nelems = 16`, `nb == 0`, allowing `tensor_fits_payload` (`nb <= rem`) to accept a 0-byte payload; for `nelems = 33`, `nb` undercounts by 1 block, risking downstream out-of-bounds reads.
  2. **Integer overflow (`src/ml_ext/gguf.zed:94-99, 210`)**: `nelems * 4`, `(nelems div 256) * 144`, and `rem * GGUF_SPEC[#maxElemsPerByte]` lack overflow guards on untrusted 64-bit wire counts/offsets.
  3. **Unchecked alignment KV type and upper cap (`src/ml_ext/gguf.zed:224-226, 338`)**: `resolve_alignment` reads `kv.scalar.ival` for `"general.alignment"` without verifying `kv.val_type` is an integer type, and `is_pow2(al)` has no upper bound (`al = 2^60` overflows `align_up(header_end, al)` in `src/ml_ext/gguf_bits.zed:329-333`).
  4. **Unbounded header counts (`src/ml_ext/gguf.zed:293-325`; `src/ml_ext/gguf_kv.zed:238-254`)**: Unlike `src/ml/llama_gguf.zed:201` (capped at `1_000_000`), `decode_body` does not cap `tcd.val` (tensor count) or `kcd.val` (KV count), and `decode_kv_array` does not cap `cnt = cd.val` against remaining bytes or a safety limit before pushing into `items`.
- **Remediation**: Enforce `nelems mod block_elems == 0` for all quantized GGML types, use checked multiplication (`max_int div factor`) before scaling, verify `kv.val_type` is an integer tag and cap `alignment <= 65536`, and cap tensor/KV/array counts against a strict upper bound and remaining buffer length.

#### H2. DLPack v1.0 Wire Descriptor: `int64` Overflow Bypassing Backing-Size Guard & Lane Truncation
- **File**: `src/tensor/dlpack_v1.zed:198, 260-272, 304, 376-382, 402, 441-442`
- **Details**:
  1. **Span overflow (`lines 260, 262, 269, 272`)**: `dl_required_span_bytes` performs unchecked `int64` arithmetic in `p * shape[i]`, `(d - 1) * strides[i]`, `numel * total_bits + 7`, and `byte_offset + ...`. A crafted descriptor can wrap the computed span negative or small, bypassing `validate_dlpack_ro_with_backing` (`line 316`).
  2. **Alignment address overflow (`line 304`)**: `eff_addr = t.data_addr + t.byte_offset` can overflow before `eff_addr mod align != 0`.
  3. **Silent lane truncation (`line 402`)**: `encode_dlpack_v1_desc` masks `t.dtype.lanes` with `bitAnd(t.dtype.lanes, 255)` even though `is_valid_dl_dtype` (`line 198`) permits any `lanes >= 1` (`lanes = 256` silently encodes `0`; `lanes = 257` corrupts to `1`).
  4. **Wire decode ordering (`lines 376-382, 441-442`)**: `read_le_bytes` does not mask element bytes to `0..255`, and `expected_len` (`line 441`) is computed before validating `ndim` (`line 442`).
- **Remediation**: Add overflow-checked mul/add helpers for `dl_required_span_bytes` and `eff_addr`, enforce `1 <= lanes <= 255` (or widen wire encoding), validate `ndim` before computing `expected_len`, and mask/validate decoded bytes to `0..255`.

#### H3. Destructive OOB `@sentinel []` Buffer Wipe in Decomposition AD, Paged KV Cache & XGBoost Hist
- **Files**: `src/tensor/decomp_ad.zed:34`; `src/ml/paged_kv_cache.zed:31, 34`; `src/ml/xgboost_hist/kernel.zed:155-156`
- **Details**:
  - `src/tensor/decomp_ad.zed:34`: `local bset(buf: [f64], i: int, v: f64) -> [f64] = if i >= 0 && i < buf.len { buf.set(i, v) } else { [] };` — any out-of-bounds write destroys the entire matrix buffer, silently returning `[]` and cascading into zero-filled downstream reads.
  - `src/ml/paged_kv_cache.zed:31, 34`: `bset` and `set_page` return `[]` on OOB, wiping an entire KV page or the page table.
  - `src/ml/xgboost_hist/kernel.zed:155-156`: `build_hist_range` falls back to `[]` on OOB `.set`, wiping histogram gradient/hessian accumulators.
- **Remediation**: Return `buf` unchanged (or propagate an explicit `#outOfBounds` error variant) instead of returning `[]` on OOB.

#### H4. Paged KV Cache: Cross-Head / Cross-Token Silent Read & Missing Dimension Overflow Guards
- **File**: `src/ml/paged_kv_cache.zed:53-68, 90, 134-136, 160-179`
- **Details**:
  1. **Cross-head / cross-token aliasing (`lines 160-179`)**: `paged_kv_get_k` and `paged_kv_get_v` validate `pos` but never check `0 <= kv_head < n_kv_heads` or `0 <= d < head_dim`. Out-of-range `kv_head` or `d` silently indexes adjacent heads or neighboring tokens within the same page.
  2. **Unchecked allocation / overflow (`lines 53-68, 90, 134, 136`)**: `kv_page_new`, `paged_kv_new`, and `paged_kv_append_block` lack upper-bound caps and overflow checks on `page_size * n_kv_heads * head_dim`, `max_pages * page_size`, `n_tokens * width`, and `seq_len + n_tokens`.
- **Remediation**: Explicitly bounds-check `0 <= kv_head < cache.n_kv_heads` and `0 <= d < cache.head_dim`, and add checked multiplication + element-count caps in `kv_page_new` / `paged_kv_new`.

#### H5. Core Tensor: Uncapped `arange`/`eye`, Unchecked `tensor_at`/`tensor_slice` Offset & Broadcast Numel Collapse
- **File**: `src/tensor/core.zed:44-57, 127, 204, 214-215, 270, 277, 371-373, 380`
- **Details**:
  1. **Uncapped constructors (`lines 204, 214-215`)**: `tensor_arange` and `tensor_eye` do not enforce `CORE_CFG[#tensorMaxElements]` (`67_108_864`), and `tensor_eye` computes `total = n * n` without overflow protection (OOM DoS / wraparound).
  2. **Unchecked backing offset (`lines 270, 277, 371-373`)**: `tensor_at` and `tensor_get_flat` index `t.data` via `tensor_index_offset` without verifying `0 <= off < t.data.len`; `tensor_slice` computes `t.offset + start * old_stride` (`line 371`) and `old_stride * step` (`line 373`) without overflow checks.
  3. **Broadcast numel collapse (`lines 127, 380`)**: `tensor_broadcast` never enforces `shape_numel(target_shape) <= tensorMaxElements`, allowing broadcast views whose `tensor_numel(t)` silently collapses to `@sentinel 0` (`line 127`).
  4. **Silent OOB masking (`lines 44-57`)**: `get_int`/`get_f64` silently return `0`/`0.0` and `set_int`/`set_f64` silently no-op on OOB.
- **Remediation**: Enforce `tensorMaxElements` and checked multiplication across `tensor_arange`, `tensor_eye`, `tensor_slice`, and `tensor_broadcast`, and validate `0 <= off < t.data.len` in `tensor_at` / `tensor_get_flat`.

#### H6. Quantized Wire Unpackers (`Q8_0` / `Q4_K`): Missing Buffer-Length & Alignment Guards (OOM DoS)
- **File**: `src/tensor/low_bit_wire.zed:56-75, 135-183`
- **Details**: Neither `unpack_q8_0_bytes` (`lines 56-75`) nor `unpack_q4_k_bytes` (`lines 135-183`) validates `numel >= 0`, `numel mod bs == 0`, or `bytes.len >= nb * bbytes`. A truncated wire buffer paired with a large untrusted `numel` allocates `nb` block structs filled with silent `0` reads via `get_int` (OOM DoS + silent data corruption), and unaligned `numel` silently drops trailing elements.
- **Remediation**: Return a tagged error (`#invalidBlockAlign | #truncated`) when `numel < 0`, `numel mod bs != 0`, or `bytes.len < nb * bbytes`.

#### H7. Decomposition AD: Missing Matrix Bounds, Singularity & SPD Guards
- **File**: `src/tensor/decomp_ad.zed:79, 90, 130, 165, 177, 187, 224`
- **Details**: Public entry points `lu_logabsdet_inplace` (`line 79`), `qr_logabsdet_inplace` (`line 130`), `cholesky_logdet_inplace` (`line 165`), and `svd_nuclear_inplace` (`line 224`) do not verify `a.len >= m * n` (or `n * n`). Furthermore, `lu_logabsdet_inplace` (`line 90`) and `cholesky_logdet_inplace` (`lines 177, 187`) lack singularity (`piv_val == 0.0`, `bget(cur, j * n + j) == 0.0`) and SPD (`diag - dsum <= 0.0`) guards, producing `NaN`/`Inf`.
- **Remediation**: Validate input buffer length, pivot magnitude, and positive-definiteness up front, returning explicit error variants (`#shapeMismatch | #singular | #notPositiveDefinite`).

#### H8. Conv2D Output Dimension Bug & Unchecked Layer Dimensions
- **File**: `src/ml/nn_layers/layers.zed:144, 168, 174, 192, 264, 323, 358, 396, 457, 482-487`
- **Details**:
  1. **Truncating-toward-zero division (`line 174`)**: `conv2d_out_dim` computes `(dim + 2 * pad - k) / stride + 1`. When `dim + 2 * pad - k` is in `(-stride, 0)` (e.g., `dim = 2, pad = 0, k = 3, stride = 2`), integer division yields `(-1) / 2 + 1 = 1`, accepting inputs strictly smaller than the kernel.
  2. **Unchecked products & sub-layer consistency (`lines 144, 168, 192, 264, 323, 358, 396, 457, 482-487`)**: Dimension products (`c_out * c_in * kh * kw`, etc.) lack overflow guards, and `transformer_block_forward` (`lines 482-487`) does not verify sub-layer weight shapes against `blk.d_model`, `d_ff`, and `head_dim`.
- **Remediation**: Reject `dim + 2 * pad < k` before dividing in `conv2d_out_dim`, add checked products, and validate all sub-layer shapes in `transformer_block_forward`.

#### H9. `ml_ext` Llama Forward & BPE Tokenizer: Missing Shape Checks & Algorithmic DoS
- **Files**: `src/ml_ext/llama.zed:204, 235, 258-288, 366`; `src/ml_ext/llama_tok.zed:83-108, 242-301`
- **Details**:
  1. `src/ml_ext/llama.zed`: `kv_cache_new` (`lines 258-265`) has no bounds/overflow checks; `kv_cache_push` (`lines 268-288`) does not check `k.len` / `v.len` against `n_kv_heads * head_dim`; `rms_norm` (`line 204`) does not check `x.len == weight.len`; `apply_rope` (`line 235`) does not validate `head_dim > 0`, evenness, or `vec.len`; `llama_layer_forward` (`line 366`) does not validate head divisibility.
  2. `src/ml_ext/llama_tok.zed`: `bpe_encode` (`lines 242-283`) runs in $O(N^2 \cdot |M|)$ time and $O(N^2)$ heap allocations (algorithmic DoS on untrusted input strings); `bpe_decode` (`lines 286-301`) has no output length cap and silently drops OOB token IDs; `online_softmax` (`lines 83-108`) propagates `NaN`.
- **Remediation**: Add explicit shape/length/divisibility guards in `ml_ext/llama.zed`, cap `bpe_encode`/`bpe_decode` input/output sizes, and switch BPE merging to a priority-queue / linked-list or rank-indexed pass.

---

### MEDIUM Severity

#### M1. GGUF (`src/ml/llama_gguf.zed`): Duplicate Tensor Names & Overlapping Payload Ranges
- **File**: `src/ml/llama_gguf.zed:230-244, 268-299`
- **Details**: Unlike `src/ml_ext/gguf.zed:108`, `gguf_validate_file_bounds` never checks for duplicate tensor names or overlapping `[offset, offset + nbytes)` byte ranges, permitting a malicious GGUF file to alias two tensor descriptors onto the same payload slice.
- **Remediation**: Reject duplicate tensor names and sort/check tensor payload intervals for non-overlap.

#### M2. Tensor Ops: Softmax Zero/Non-Finite Division & Broadcast-Reduce Overflow
- **File**: `src/tensor/ops.zed:139-145, 251, 290, 341, 380, 417`
- **Details**: `tensor_softmax` (`line 251`) and `tensor_softmax_axis` (`line 417`) divide by `exps.s` / `s` without checking `s > 0.0` or finiteness (propagating `NaN`/`Inf` on `-Inf`/`NaN` inputs); `tensor_log`, `tensor_sqrt`, and `tensor_exp` (`lines 139-145`) do not guard `#nonFinite`; `n_out = outer * inner` (`lines 290, 341, 380`) lacks overflow checks on large broadcast views.
- **Remediation**: Guard `s <= 0.0 || !is_finite(s)` in softmax and use checked multiplication for `outer * inner`.

#### M3. Transformer Block: $O(n)$ `int_to_f64` Loop & Negative `q_pos_offset` Edge Case
- **File**: `src/ml/transformer_block.zed:52-56, 170, 306-318`
- **Details**: `int_to_f64(n)` (`lines 52-56`) converts integers via a `while i < n` loop (`pos_offset = 1_000_000` spins 1M iterations, and negative values silently return `0.0`); in `gqa_paged_attention` (`lines 306-318`), negative `q_pos_offset` yields `k_lim <= 0`, `zeros(k_lim) == []`, and `rsum == 0.0` in `softmax_scores`.
- **Remediation**: Replace the loop with built-in `f64(n)` conversion and validate `q_pos_offset >= 0`.

#### M4. Torch Tensor: `tensor_reshape` Silently Corrupts Non-Contiguous Strides
- **File**: `src/ml/torch_tensor.zed:73-78`
- **Details**: `tensor_reshape` does not check `is_contiguous_tensor(t, n)` before overwriting strides with contiguous strides, silently scrambling transposed or sliced views.
- **Remediation**: Materialize non-contiguous tensors before reshaping (or return `#nonContiguous`).

#### M5. Unified Optimizers: Missing Parameter/Gradient/State Length Equality Guards
- **File**: `src/ml_unified/nn/optim.zed:38-55, 72-107`
- **Details**: `sgd_step` and `adamw_step` never verify `params.len == grads.len == state.len`; mismatched lengths silently read `0.0` via `get_f64`.
- **Remediation**: Validate equal buffer lengths and return `#shapeMismatch` on mismatch.

#### M6. ODE Adjoint Kernels: Unbounded `steps` Trajectory Tape (OOM DoS)
- **File**: `src/ml_ext/ode_ad_kernels.zed:12-454`; `src/ml_ext/ode_scan.zed:4, 403, 473`
- **Details**: `ode_ad_kernels.zed` allocates full $O(\text{steps})$ trajectory tapes (`xs`, `vs`, `dxs`, `dvs`) with no upper cap on `steps`.

---

### LOW / Informational (AD Implementation vs. Docstring Discrepancies)

- **`src/tensor/ad.zed:149-164`**: `ad_grad_recurrence_linear`, `ad_grad_recurrence_revolve`, and `ad_grad_recurrence_online` all invoke identical `grad(ad_state_rec8, x)` (8-step unrolled) rather than Revolve checkpointing over `ad_state_recurrence`.
- **`src/ml_ext/ode_scan.zed:4, 403, 473` vs. `src/ml_ext/ode_ad_kernels.zed:12-454`**: Docstrings claim "Zero manual adjoints, zero Wengert tapes" and Revolve checkpointing, while runtime execution delegates to hand-written discrete adjoints holding full $O(\text{steps})$ trajectory tapes.
- **`src/ml_unified/nn/optim.zed:270`**: Docstring claims compiler-AD `vjp` with zero manual backprop, while the body calls manual analytical `mlp_vjp_grad`.

---

## 3. Perceus RC Churn Hotspots

### CRITICAL Severity (`RC >= 2` Aliasing Defeating In-Place Reuse)

#### RC1. Paged KV Cache: Page Aliasing Forces Full-Page CoW Copy on Every Token Append
- **File**: `src/ml/paged_kv_cache.zed:93-96, 143-146, 213-214`
- **Mechanism**: Extracting `cur_page = cache.pages[page_idx]` leaves `cache.pages` live across `write_page_slot(cur_page, ...)` until `set_page(cache.pages, page_idx, upd_page)`. Because both `cache.pages` and `cur_page` hold references to the page struct and its `k_data`/`v_data` buffers, `RC >= 2` on every `.set(...)`, triggering a full CoW clone of both KV page buffers on every single token append—completely defeating the module's advertised `RC == 1` in-place update.
- **Remediation**: Swap a temporary empty/placeholder `KvPage` into `cache.pages` at `page_idx` before calling `write_page_slot` (dropping the container's reference so `RC(cur_page) == 1`), then write `upd_page` back into `cache.pages`.

#### RC2. `ml_ext` Llama Decode Loop: Layer KV Cache Aliasing + Outer Array Rebuild Per Token
- **File**: `src/ml_ext/llama.zed:189-195, 275-278, 303-325, 408-428`
- **Mechanism**:
  1. In the layer loop (`lines 408-428`), `c_in = caches[l]` keeps `caches` live across `llama_layer_forward` -> `kv_cache_push` (`lines 275-278`), forcing `RC >= 2` CoW copies of `k_slots` and `v_slots` on every layer of every decode token, and `cs' = cs.push(c_next)` allocates a brand-new outer `[KvCache]` array every step.
  2. `quant_matvec` `#f64` (`lines 189-195`) re-wraps a `Tensor` struct on every matvec.
  3. `gqa_attention_step` (`lines 303-325`) heap-allocates fresh `scores` and `probs` arrays per head, per layer, per token.
- **Remediation**: Use take/replace ownership transfer on `caches[l]` (or update in place with `caches.set(l, ...)` after moving out), fuse `scores`/`probs` into a single pass (online softmax), and avoid per-call `Tensor` re-wrapping.

---

### HIGH Severity

#### RC3. Decomposition AD: `RC >= 2` Aliasing + Double Matrix Factorization
- **File**: `src/tensor/decomp_ad.zed:145-152, 272-332`
- **Mechanism**: `ad_*_vjp` passes `a` into `*_inplace(a, ...)` while keeping `a` live for the subsequent `lu_inv(m2(..., a))` or `svd_jacobi(m2(..., a))`. This forces an `RC >= 2` CoW copy on the first `bset` AND factorizes the same matrix twice. Additionally, `qr_logabsdet_inplace` (`lines 145-152`) allocates a Householder vector `v` via `.push` on every column.
- **Remediation**: Return the factorized matrix from `*_inplace` so the VJP reuses the factors directly (eliminating both the `RC >= 2` clone and the second factorization), and reuse a single scratch vector across QR columns.

#### RC4. Neural-Net Layers: Per-Query Allocation, Redundant `exp()` & $O(n)$ RoPE Conversion
- **File**: `src/ml/nn_layers/layers.zed:375, 383, 418, 447`
- **Mechanism**: `sdpa_apply` allocates `zeros(k_lim)` per `(h, tq)` (`line 418`) and recomputes `exp(scores[tk] - rmax) / rsum` `head_dim` times per `(tq, tk)` (`line 447`); `rope_apply` invokes $O(n)$ `int_to_f64` inside nested `(t, h, j)` loops (`lines 375, 383`).
- **Remediation**: Normalize `scores` in place once per `(h, tq)` before the `head_dim` dot product, and replace `int_to_f64` with `f64(...)`.

#### RC5. `src/ml/llama.zed`: $O(T^2 \cdot d)$ History Re-Validation & Per-Token Weight Re-Validation
- **File**: `src/ml/llama.zed:163-177, 265, 449`
- **Mechanism**: `mha_causal_step` (`line 265`) re-validates the entire KV history on every decode step ($O(T^2 \cdot d)$); `llama_layer_step` (`line 449`) re-validates all 7 weight matrices on every token; `softmax_stable` (`lines 163-177`) allocates two separate `[f64]` arrays via `.push`.
- **Remediation**: Validate weights once at model load, validate only the newly appended KV slot per step, and scale `softmax_stable` in place on the single `RC == 1` `exps` buffer.

#### RC6. GGUF Byte-by-Byte Payload Copy (`src/ml_ext/gguf.zed`)
- **File**: `src/ml_ext/gguf.zed:262-266, 350-354`
- **Mechanism**: Copies the entire `tensor_data` payload byte-by-byte via `.push` (multi-GB models trigger dozens of geometric reallocations and full-buffer copies).
- **Remediation**: Return a zero-copy `(offset, len)` view into the backing buffer or slice once with pre-reserved capacity.

#### RC7. BPE Encoder $O(N^2)$ Heap Churn (`src/ml_ext/llama_tok.zed`)
- **File**: `src/ml_ext/llama_tok.zed:268-279`
- **Mechanism**: `bpe_encode` rebuilds `cur` from scratch via `.push` on every merge iteration, causing $O(N^2)$ allocator churn.
- **Remediation**: Perform merges in place with compaction or a doubly-linked index buffer.

---

### MEDIUM & LOW Severity

- **M-RC1 (`src/ml/transformer_block.zed:216-225, 256, 309`)**: `gqa_attention` and `gqa_paged_attention` allocate `zeros(k_lim)` per `(qh, tq)`, and `softmax_scores` computes `exp(...)` twice per element.
- **M-RC2 (`src/tensor/ops.zed:44-56, 67-79, 243-256, 381-418`; `src/tensor/core.zed:187-191, 284-288`)**: Unreserved `.push` growth across tensor constructors/ops; `tensor_softmax` allocates two buffers instead of scaling `exps` in place; `tensor_softmax_axis` recomputes `tensor_flat_offset` 3x per element.
- **M-RC3 (`src/ml/xgboost_hist/kernel.zed:202-222, 242-255`)**: Allocates `n_tiles` `FeatureHist` structs (2 arrays each) plus $O(n_{\text{tiles}})$ intermediate `hist_add` `.push` allocations per feature per split.
- **M-RC4 (`src/ml_unified/nn/optim.zed:38-55, 72-107, 140-203`)**: `sgd_step` and `adamw_step` allocate 2-3 fresh `[f64]` arrays via `.push` every optimizer step instead of `RC == 1` `.set` in-place updates; `mlp_vjp_grad` allocates `hs`, `ds`, and `dh` per sample.
- **L-RC1 (`src/ml/llama_gguf.zed:341-362`)**: Docstring advertises a zero-alloc key scan, yet `ascii_u8_to_str(k)` heap-allocates a `String` on every matching-length key.

---

## 4. Prioritized Remediation Summary

1. **Immediate Security / Memory-Safety Fixes**:
   - Fix GGUF quantized block alignment, overflow guards, alignment cap, and header count caps (`src/ml_ext/gguf.zed`, `src/ml_ext/gguf_kv.zed`, `src/ml/llama_gguf.zed`).
   - Add overflow-checked span/address math and fix `lanes` truncation in `src/tensor/dlpack_v1.zed`.
   - Add buffer-length and block-alignment validation in `src/tensor/low_bit_wire.zed`.
   - Eliminate all destructive `else { [] }` OOB sentinels in `src/tensor/decomp_ad.zed`, `src/ml/paged_kv_cache.zed`, and `src/ml/xgboost_hist/kernel.zed`.
   - Add `kv_head`/`d` bounds checks in `src/ml/paged_kv_cache.zed` and fix `conv2d_out_dim` in `src/ml/nn_layers/layers.zed`.
2. **Immediate Perceus RC Throughput Fixes**:
   - Break `RC >= 2` container aliasing via take/replace in `src/ml/paged_kv_cache.zed` and `src/ml_ext/llama.zed`.
   - Reuse factorized matrices in `src/tensor/decomp_ad.zed` VJPs and eliminate per-token weight/KV re-validation in `src/ml/llama.zed`.
   - Replace $O(n)$ `int_to_f64` loops with `f64(n)` in `src/ml/transformer_block.zed` and `src/ml/nn_layers/layers.zed`, and eliminate the byte-by-byte payload copy in `src/ml_ext/gguf.zed`.
3. **Test Hygiene & Doc Alignment**:
   - Wrap the 49 zero-arg `test_*` functions across the 18 test files in explicit `test "..." { ... }` blocks to reach 0 `W_UNCALLED_TEST_FN` warnings.
   - Align AD docstrings/implementations in `src/tensor/ad.zed`, `src/ml_ext/ode_scan.zed`, and `src/ml_unified/nn/optim.zed`.
