# Zed Language, Syntax, Packed Layouts, FFI, Security, Numerics, and CLI Reference

This document specifies Zed's surface grammar, `::` namespace/facet queries and symbol quoting (`sym::ref`), Option A packed primitive and Hurwitz arrays, word-granularity `@dense [T]` bit-packing, zero-copy `@borrowed` slice FFI, monomorphized user generics, `RC == 1` auto swap-out, explicit SIMD lowering, BiMaps/`KeyPath`/`#remap`, `Tensor` and Gauss-Kronrod quadrature, compile-time `mix` staging and hygienic `compile(...)`, `taint` + `@sanitizer`, and declarative CLI argument parsing across [`ZedPL/zedc`](https://github.com/ZedPL/zedc) and [`ZedPL/libzed`](https://github.com/ZedPL/libzed).

- **Website & Docs:** <https://zedpl.org/>
- **Wiki Quick-Start:** [Language Features](../wiki/Language-Features-v091.md)
- **Related Guides:** [Concurrency, Blocking, and Reactive Systems](./CONCURRENCY_BLOCKING_AND_REACTIVE.md) | [Networking, Pure-Zed DNS, and `zedqlite`](./NET_PERSISTENCE_AND_ZEDQLITE.md)
- **Normative Specs:** [`design/02-lexical-and-syntax/02-grammar-and-surface.md`](../../design/02-lexical-and-syntax/02-grammar-and-surface.md) | [`design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md`](../../design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md) | [`design/05-compilation-and-runtime/06-ffi-and-interoperability.md`](../../design/05-compilation-and-runtime/06-ffi-and-interoperability.md)

## 1. Final Surface Grammar & `::` / `sym::ref` Namespace Queries

Zed enforces three fail-closed surface grammar rules uniformly across the PEG grammar (`zed/grammar/syntax.peg`), self-hosted parser, LSP quick-fix engine (`zed/selfhost/lsp/quickfix.zed`), TextMate grammar (`editors/textmate/`), and VS Code extension (`zed/tooling/vscode_ext/`).

### 1.1 Mandatory Leading Dot on `initial .acc` Loop Fields (`E_SYN_UNDOTTED_FIELD_REF`)

Inside any `loop` declaring a dot-exposed state field (`initial .acc = e0;`), **every** read (`.acc`, `while .acc < n;`), next-state write (`.acc' = ...;` at loop top level and inside nested `if`/`match` branches), and mutating method call (`.acc*.push(v);`) targeting that field must carry the explicit leading `.` prefix (`DotFieldRef = '.' Name` in `Primary`, plus `.Name` in `BindTarget`).

- Undotted references (`acc`, `acc'`, `acc*.push(v)`) to an `initial .acc` field fail closed with **`E_SYN_UNDOTTED_FIELD_REF`** and an automated `FormatOnly` LSP quick-fix inserting `.`.
- Private non-dotted loop locals (`initial tmp = 0;`) continue to use bare `tmp` and `tmp'`.
- Member accesses (`r.acc`, `r?.acc`, `r*.acc()`) and record or named-argument labels (`acc: v`) are unaffected.

### 1.2 Hard Error on Stray Semicolons & Non-Bound `if`/`for` (`E_SYN_EMPTY_STMT`)

Zed has no empty-statement AST node. Any stray `;` fails closed at parse time with **`E_SYN_EMPTY_STMT`** (*"stray empty statement `;` is not allowed"*) and a verified `FormatOnly` quick-fix deleting the stray `;`:

| Context | Normative Rule | Example |
| --- | --- | --- |
| Non-bound `if` statement | **No trailing `;`** (`E_SYN_EMPTY_STMT` if present) | `if cond { .acc' = .acc + 1; }` |
| Non-bound `for` statement | **No trailing `;`** (`E_SYN_EMPTY_STMT` if present) | `for x in xs { .out*.push(x); }` |
| Bound / expression `if`, `for`, `match`, `loop` | **Mandatory trailing `;`** | `v = if cond { 1 } else { 2 };` |
| Brace-less expression `if` | Symmetric `if c then a else b` (mandatory `else`, `E_IF_THEN_MISSING_ELSE`, `E_MIXED_IF_BRANCH_FORM`) | `sign = if x < 0 then -1 else 1;` |
| Braced declarations (`struct`, `interface`, braced `f(x) { ... }`) | End at `}` (**no trailing `;`**) | `struct Point { x: f64, y: f64 }` |
| Stray `;` or double `;;` | Hard error **`E_SYN_EMPTY_STMT`** | `{ ; x = 1; }`, `x = 1;;` |
| Redundant trailing record / `return` in block | Advisory **`W_REDUNDANT_BLOCK_RETURN`** with `BehaviorPreserving` quick-fix | `{ x = 1; { a: x } }` -> `{ x = 1; .a = x; }` |
| Quoted symbol reference (`sym::ref`) | Quotes `sym` (`mod.f::ref`, `Type.method::ref`, `Struct.field::ref`) with exact static type & zero eager eval | `with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref) with onAbort(onAbort::ref)` |

### 1.3 `::` Facet / Introspection Reads & `sym::ref` Symbol Quoting

Zed uses `ReadSuffix = '::' Name` (`zed/grammar/syntax.peg`) as its single collision-free namespace operator for facet reads (`main::files`, `main::args`, `p::bytes`, `f::blocking`, `f::cost`, `f::depth`, `x::units`), compile-time reflection (`::zir`, `::shape`, `::fields`, `::constraints`/`::min`/`::max`/`::range`, `::grade`), runtime provenance (`::keypath`, `::origin`, `::keypaths`, `::names`), and canonical symbol quoting (**`sym::ref`** — referencing a named symbol as a first-class metadata/reflection reference without introducing quote-character ambiguity against strings or primed loop writes `.acc'`).

### 1.4 Runnable Final-Grammar Example

<pre><code>PortCaps = [];

<i>/// Computes the sum of positive integers and collects them using canonical dot-assign syntax.</i>
sum_positives(xs: [<b>int</b>]) -&gt; { total: <b>int</b>, kept: [<b>int</b>] } = <b>loop</b> i {
    <b>initial</b> .total = 0;
    <b>initial</b> .kept: [<b>int</b>] = [];
    <b>while</b> i &lt; xs.len;
    v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; <b><i>@sentinel</i></b> 0;
    <b>if</b> v &gt; 0 {
        .total' = .total + v;
        .kept*.push(v);
    }
};</code></pre>

Automated migration from legacy syntax is provided by pure-Zed `zed/selfhost/tooling/codemod_v091_grammar.zed` (`bash scripts/lib_zed_repo_gate.sh run codemod`) and the LSP code actions in `zed/selfhost/lsp/quickfix.zed`.

---

## 2. Packed Unboxed Arrays, Hurwitz Algebras, and `@dense [T]`

Zed unifies flat unboxed array storage across all fixed-width primitives, all three higher Hurwitz normed division algebras, `@unboxed` structs, and opt-in word-aligned `@dense [T]` bit-packed arrays (`zed/selfhost/check/pillars/packed_layout.zed`, `zed/prelude/rt_core/abi_layout.zed`, `zed/prelude/rt_core/rt_packed_prim.zed`, `zed/prelude/rt_core/rt_packed_hurwitz.zed`, `zed/prelude/rt_core/rt_packed_dense.zed`).

```mermaid
flowchart LR
    A["Array Type [T]"] --> B{"Layout Class"}
    B -->|"Option A sub-byte (bool, f4, u1..u7, int[0..=255])"| C["1 B Flat Stride (elem_rc = 0)"]
    B -->|"Fixed Primitives (1/2/4/8/16 B)"| D["Exact Native Width (S1_ARR_AUX_PACKED_F32 / FLAT)"]
    B -->|"Hurwitz (complex, quat, oct)"| E["Contiguous AoS (2x / 4x / 8x carrier)"]
    B -->|"Opt-in @dense [T] (1 <= W <= 63)"| F["LSB-First Word-Aligned Packing (+1 Guard Word if non-pow2)"]
    B -->|"@unboxed struct T"| G["Inline AoS Flat Structs (S1_ARR_AUX_UNBOXED)"]
```

### 2.1 Option A Packed Primitives & All Three Hurwitz Algebras

Under **Option A** (`design/04-type-system-and-verification/05-numerics-and-approx.md` §8.5), default `[T]` arrays store every element with `elem_rc = 0` and natural alignment so indexing avoids bit-shift overhead and remains directly byte-addressable for SIMD and C FFI:

| Array Type | Element Stride | Alignment | Runtime Layout / Notes |
| --- | --- | --- | --- |
| `[bool]`, `[f4]`/`[fp4]`/`[nf4]`, `[u1..u8]`, `[i1..i8]`, `[int[0..=255]]` | `1 B` | `1 B` | Option A 1-byte flat storage (`elem_rc = 0`) |
| `[u9..u16]`, `[i9..i16]`, `[f16]`, `[bf16]` | `2 B` | `2 B` | Exact 2-byte flat storage |
| `[f32]`, `[u17..u32]`, `[i17..i32]` | `4 B` | `4 B` | Exact 4-byte packed (`S1_ARR_AUX_PACKED_F32` for `[f32]`) |
| `[f64]`, `[i64]`, `[u64]` | `8 B` | `8 B` | Exact 8-byte flat (`S1_ARR_AUX_FLAT`) |
| `[u65..u128]`, `[i65..i128]`, `[f128]` | `16 B` | `16 B` | Exact 16-byte flat storage |
| `[complex(T)]` / `[Complex(T)]` (`T` in `f16`/`f32`/`f64`) | `2 * sizeof(T)` | `alignof(T)` | Contiguous `(re, im)` AoS (`8 B` for `f32`, `16 B` for `f64`) |
| `[quat(T)]` / `[Quat(T)]` (`T` in `f16`/`f32`/`f64`) | `4 * sizeof(T)` | `alignof(T)` | Contiguous `(w, i, j, k)` AoS (`16 B` for `f32`, `32 B` for `f64`) |
| `[oct(T)]` / `[Oct(T)]` (`T` in `f16`/`f32`/`f64`) | `8 * sizeof(T)` | `alignof(T)` | Contiguous `e[8]` AoS (`32 B` for `f32`, **64 B cache line** for `f64`) |
| `@unboxed struct T` in `[T]` | `sizeof(T)` | `alignof(T)` | Inline AoS (`S1_ARR_AUX_UNBOXED`, `0` per-element RC) |

### 2.2 Opt-In `@dense [T]` Word-Granularity Bit-Packing

Opting into `@dense [T]` packs elements of exact bit-width $`1 \le W \le 63`$ contiguously LSB-first at bit offset `idx * W` (`@dense [bool]` at `W = 1`, `@dense [f4]` at `W = 4`, `@dense [int[0..=7]]` at `W = 3`; for ranged `int[lo..=hi]`, $`W = \max(1, \lceil \log_2(\text{hi} - \text{lo} + 1) \rceil)`$). Backing storage is rounded to native target words (`word_bits = 64` on 64-bit CPUs/Wasm, `32` on 32-bit MCUs/GPUs, `8` on 8-bit MCUs; `zed/backend/abi/dense_word_lower.zed`):

- **Allocation geometry:** `data_words = ceil(len * W / word_bits)`. When `len > 0` and `W` divides `word_bits` (`W` in `{1, 2, 4, 8, 16, 32}` on 64-bit), `alloc_words = data_words` (`0` guard words). For any non-divisor straddling width (`W = 3, 5, 6, 7, 9..63`), `alloc_words = data_words + 1` adds one **private zero guard word**, enabling branchless 2-word aligned loads (and single unaligned `u64` loads for `W <= 57`) with zero out-of-bounds reads.
- **Canonical tail-zero invariant:** Every bit at global index `b >= len * W` in the final data word and guard word is strictly `0`, unlocking mask-free word-wide `==`, `hash`, `popcount`, and bitwise `and`/`or`/`xor` on discrete types (`bool`, integers, ranges).
- **Guard-word write isolation:** Stores guard the high-word write on `bit_off + W > word_bits` so valid writes (`idx < len`) never write to `words[data_words]`.
- **Header flags (`libzed_rt_pure.a`):** `S1Arr` sets `S1_ARR_AUX_PACKED | S1_ARR_AUX_DENSE` with `S1_ARR_AUX_FLAT = 0`, `S1_ARR_AUX_SHARED_COW = 0`, and `elem_rc = 0`, storing `W` in `hi48.elem_bits`.
- **Slicing:** `slice(start, end)` on `@dense [T]` returns a repacked owning `@dense [T]` copy starting at bit `0` preserving the guard word and canonical tail-zero invariant.

---

## 3. Zero-Copy `@borrowed` Slice FFI, Monomorphized Generics, Auto Swap-Out, and SIMD

### 3.1 Zero-Copy `@borrowed` Read-Only Slice FFI

Zed exposes zero-copy foreign buffer passing through the `@borrowed` parameter annotation on `@foreign("c", ...)` declarations (`zed/selfhost/check/borrowed_ffi/borrowed_slice_ffi.zed`, `zed/selfhost/check/pillars/borrowed_dense_ffi.zed`, `zed/selfhost/codegen/pillar_ffi_abi.zed`, `zed/selfhost/zedc_full/boot_dense_borrow.zed`). The compiler verifies loan lifetimes statically and lowers `@borrowed` parameters directly to read-only C slice pairs via `s1_bytes_borrowed_ptr`/`s1_bytes_borrowed_len` and `s1_arr_borrowed_ptr`/`s1_arr_borrowed_len` (and in pure-Zed ECS stores, `BorrowedSlice` via `store_borrowed_slice` in `zed/prelude/rt_core/rt_ecs_packed_store.zed`):

- **Contiguous primitives, Hurwitz algebras, `Bytes`, `Utf8String`, and `@unboxed [T]`:** Lower to `(const T *ptr, size_t len)` with zero heap copies (`0` copies on flat buffers; wide-trie views auto-flatten once).
- **Opt-in `@dense [T]`:** Lowers strictly to raw bytes `(const uint8_t *ptr, size_t byte_len)` where `byte_len == (len * W + 7) >> 3` (private word padding and guard word excluded; trailing logical bits `0`). Attempting to borrow `@dense [T]` as a typed element pointer `(const T *, size_t)` fails closed at compile time with **`E_DENSE_ELEM_PTR_BORROW`**.
- **Static safety diagnostics:** `E_FFI_BORROWED_MUTATION`, `E_FFI_BORROWED_ESCAPE`, `E_FFI_BORROWED_LIFETIME`, `E_FFI_BORROWED_ALIAS`, `E_FFI_BORROWED_NON_CONTIGUOUS`, `E_FFI_BORROWED_ALIGN_BOUNDS`, `E_FFI_BORROWED_RC_DRIFT`, and `E_FFI_BORROWED_INVALID_SIG`.
- **Unique out-buffer pattern:** Foreign kernels producing output buffers never mutate a borrowed input; the bridge allocates a fresh `rc == 1` output buffer so subsequent Zed code reuses it in place under Perceus.

<pre><code><b><i>@foreign</i></b>("libmath_kern", "f32_dot")
f32_dot(<b><i>@borrowed</i></b> a: [<b>f32</b>], <b><i>@borrowed</i></b> b: [<b>f32</b>]) -&gt; <b>f32</b> <b>with</b> <b>commutes</b>(<b>#all</b>);

<b><i>@foreign</i></b>("libquant_kern", "unpack_fp4_dot")
unpack_fp4_dot(<b><i>@borrowed</i></b> w: <b><i>@dense</i></b> [<b>f4</b>], n: <b>u64</b>, <b><i>@borrowed</i></b> x: [<b>f32</b>]) -&gt; <b>f32</b> <b>with</b> <b>commutes</b>(<b>#all</b>);</code></pre>

### 3.2 Monomorphized User Generic Structs (`Handle(T)`, `Assets(T)`)

User-defined generic structs and functions are monomorphized with full layout propagation (`zed/selfhost/check/pillars/mono_types.zed`, `zed/selfhost/check/pillars/monomorph.zed`):

- Supports parameterized structs such as `struct Handle(T)`, `struct Assets(T)`, and `@unboxed struct Pair(A, B)`, propagating packed primitive, Hurwitz, `@dense`, and `@unboxed` field layouts into each concrete instantiation.
- Enforces finite-subterm termination (`MONO_MAX_DEPTH = 16`) with fail-closed diagnostics: `E_GENERIC_UNKNOWN`, `E_GENERIC_ARITY`, `E_GENERIC_CYCLE`, `E_GENERIC_NONFINITE`, `E_GENERIC_UNBOUND_PARAM`, `E_GENERIC_DENSE_ARG`, and `E_GENERIC_UNBOXED_REJECT`.

<pre><code>PortCaps = [];

<b>struct</b> Handle(T) { id: <b>int</b>, generation: <b>int</b> }

<b>struct</b> Assets(T) { items: [T], generations: [<b>int</b>] }</code></pre>

### 3.3 Nested Container `RC == 1` Auto Swap-Out (`cs[c]*.method(...)`)

Mutating an element inside a nested container via `cs[c]*.push(x)` (or `s.cs[c]*.method(args)`) would naively bump the inner element's refcount to `2` during indexing, defeating Perceus in-place reuse. `zed/selfhost/check/swapout/auto_swapout_plan.zed` statically verifies four fail-closed preconditions before lowering to `s1_arr_take_slot` / `s1_arr_put_slot` / `s1_arr_restore_slot`:

1. The container root is a loop `initial` state variable (not a module global; `#nonLoopState`).
2. The root is not free in any method argument or inner index expression (`#aliasedArg`, `#aliasedIndex`).
3. The invoked mutating method is either `#infallible` or `#fallibleRestitutable` (`OutcomeDisjointRestitution`, formally proved in Lean 4; `#unrestorableErr` rejects opaque fallible calls).
4. The slot element is an RC-managed heap type (`#array`, `#boxedStruct`, `#map`, `#set`, `#bytes`, `#utf8String`, `#rcBox`).

<pre><code>PortCaps = [];

append_bucket(buckets: [[<b>int</b>]], idx: <b>int</b>, val: <b>int</b>) -&gt; [[<b>int</b>]] = <b>loop</b> step {
    <b>initial</b> .cs = buckets;
    <b>while</b> step &lt; 1;
    <b>if</b> idx &gt;= 0 &amp;&amp; idx &lt; .cs.len {
        .cs[idx]*.push(val);
    }
}.cs;</code></pre>

### 3.4 Explicit `f32x4` / `f32x8` / RVV / WASM SIMD128 Lowering Across Backends

Contiguous packed arrays (`[f32]`, `[f64]`, `[u8]`) vectorize across all native and WebAssembly backends without C intrinsics:

| Backend | Vector Widths & Key Passes | Source Files |
| --- | --- | --- |
| **AArch64 (NEON)** | `f32x4` (`.4S`: `FADD`, `FSUB`, `FMUL`, `FDIV`, `@approx`-gated `FMLA`, `DUP`, `FADDP`, `LDP Q`/`STP Q` 8-`f32` pair transfers) | `zed/backend/arm64_full/arm64_neon_f32x4.zed`, `arm64_neon_f32x4_loop_vec.zed` |
| **x86-64 (AVX2 / FMA3 / AVX-512 SWAR)** | `f32x8`, `f64x4`, byte counts, reductions, `@approx`-gated `vfmadd213sd`/`vfmadd231pd` (strict non-contracting IEEE-754 verified by `x64_avx2_nc_verify.zed`) | `zed/backend/x64_full/x64_avx2_f32x8.zed`, `x64_avx2_f32x8_loop_vec.zed`, `x64_avx2_fma_autovec.zed`, `avx512_swar.zed` |
| **RISC-V (RV64GCV / RVV)** | Vector `e32`/`e64` FP & integer encoding and RVV peephole optimization | `zed/backend/riscv64_full/encode_fp_rvv.zed`, `peephole_rvv.zed` |
| **WebAssembly (SIMD128)** | `v128` `f32x4` / `f64x2` / byte vectorization & loop transforms | `zed/backend/wasm_full/wasm_simd128_f32x4.zed`, `wasm_simd128_f64x2_vec.zed` |

Every SIMD pass skips `@cryptosafe` functions verbatim (`#cryptosafeSkipped`) and enforces strict IEEE-754 non-contraction unless `@approx` is explicitly in scope (`#strictFpContractForbidden`).

---

## 4. BiMaps, `KeyPath` Provenance, `#remap`, `Tensor` / Gauss-Kronrod, Staging (`mix` / `compile`), & `taint` + `@sanitizer`

### 4.1 BiMaps (`K <-> V`), `KeyPath` Provenance, & `#remap` (`as`/`into`)

- **Bijective Maps (`K <-> V`):** Literal `{ k <-> v }` and spread `{ ...a, ...b }` enforce strict 1-to-1 key/value bijectivity left-to-right, evicting conflicting prior keys or values (`design/03-core-calculus-and-semantics/03-collections-and-remapping.md`).
- **`KeyPath` provenance (`zed/selfhost/check/elab/lower_expr_keypath.zed`):** Runtime provenance queries (`::keypath`, `::origin`, `origin.show`, `origin.keypath`, `::keypaths`, `::names`) lower to `KeypathQuery` with zero overhead when unused.
- **Declarative `#remap` (`as`/`into` -> `#reindex`, `zed/selfhost/check/elab/lower_expr_remap.zed`):** Re-indexing clauses `xs as (k -> v) into (...)` and `><` parallel reductions elaborate to validated, RC-balanced `#reindex` operations with `ZirInjectivityCert` proofs preserving the Remap Conservation Law.

### 4.2 `Tensor` / `linalg` & Adaptive 15-Point Gauss-Kronrod Quadrature

- **`libzed::tensor` (`ZedPL/libzed/src/tensor/`):** Dense `Tensor` operations (`core.zed`, `ops.zed`, `contract.zed`), linear algebra (`linalg.zed`: `lu_factor`, `lu_solve`, `lu_det`, `lu_inv`, `cholesky_factor`, `cholesky_solve`, norms), QR (`qr.zed`), eigensolvers (`eigen.zed`), reverse/forward AD (`ad.zed`, `decomp_ad.zed`), low-bit quantization (`quant.zed`, `low_bit_quant.zed`), and DLPack v1 interop (`dlpack_v1.zed`).
- **Adaptive 15-point Gauss-Kronrod (`G7, K15`) quadrature (`zed/selfhost/stage1_driver/lower_integral_gk.zed`):** `gk15_panel(f: f64 -> f64, a: f64, b: f64) -> (f64, f64)` and `gk15_integrate(f, a, b, tol, max_depth) -> f64` integrate arbitrary `f64 -> f64` functions on `[a, b]` (exact up to polynomial degree 23 per panel) with adaptive subdivision bounded by `tol` and `max_depth`.

### 4.3 Universal Partial Evaluation (`mix`) & Hygienic `compile(...)` (Replacing `@comptime`/`@specialize` and `@macro`/`quote`)

Zed intentionally omits separate `@comptime` / `@specialize` attributes and token-based `@macro` / `quote` systems from `zed/grammar/syntax.peg`. Instead, compile-time specialization and hygienic metaprogramming are unified in three kernel mechanisms (`design/04-type-system-and-verification/06-contracts-and-proofs.md` §8, `design/05-compilation-and-runtime/02-interleaved-check-pe-dag.md` §2.10):

1. **Universal `S0` Partial Evaluation (`mix`):** Any pure function called with compile-time known arguments or `TargetSpec` parameters specializes automatically via call-site polyvariant specialization with α-invariant `CanonicalSpecHash` deduplication and `0 B` dead-target tree-shaking.
2. **Typed Introspection (`::zir`, `::shape`, `::fields`, `::constraints`, `::cost`, `::grade`):** Inspects checked program graphs, struct fields, domain ranges, and complexity facts directly as immutable Zed values.
3. **Hygienic `compile(zir, ...)`:** Compiles hash-consed, positionally addressed `Zir` DAGs into verified native or runtime code without identifier capture (hygienic by construction).

### 4.4 Taint Noninterference (`taint(...)`) & `@sanitizer`

`zed/selfhost/check/taint/` tracks taint labels (`with taint(#user)`, `with taint(#untrusted)`, `with taint(#secret)`, `with taint(#clean)`) across operators, string interpolation (`"${x}"`), closures, records, and higher-order functions (`zed/corpus/20-taint.zed`):

- Sinks interpreting text as code (SQL queries, HTML markup, regexes, executable paths) demand `taint(#clean)`.
- Only functions explicitly annotated **`@sanitizer`** may lower taint from `#user`/`#untrusted` to `#clean`, and every `@sanitizer` is audited in the compiler's obligations report.
- Combining `with taint(#secret)` with **`@cryptosafe`** enforces branchless constant-time execution and stack/register wiping end-to-end.

<pre><code><b><i>@sanitizer</i></b>
sanitize_html(s: <b>Utf8String</b> <b>with</b> <b>taint</b>(<b>#user</b>)) -&gt; <b>Utf8String</b> <b>with</b> <b>taint</b>(<b>#clean</b>) = s
    .split("&amp;")
    .concat("&amp;amp;")
    .split("&lt;")
    .concat("&amp;lt;")
    .split("&gt;")
    .concat("&amp;gt;");

render_item(line: <b>Utf8String</b> <b>with</b> <b>taint</b>(<b>#user</b>)) -&gt; <b>Utf8String</b> <b>with</b> <b>taint</b>(<b>#clean</b>) =
    "&lt;li&gt;${sanitize_html(line)}&lt;/li&gt;";</code></pre>

---

## 5. Declarative `@opt` / `@positional` Struct Facets, `@cli` on `main`, & ISO 8601 Dates

Executable programs enter at `main(m: MainArgs) -> int`, receiving arguments explicitly via `m.args: [Utf8String]` (`design/03-core-calculus-and-semantics/06-ports-capabilities-and-units.md` §6.4). Zed provides both compile-time validated field-level `@opt(...)`/`@positional` + `@cli` on `main(m: MainArgs, opts: Opts)` and pure (`PortCaps = []`) declarative CLI schema parsers:

1. **Compile-Time Declarative `@opt` / `@positional` Struct Facets & `@cli` on `main` (`zed/selfhost/syntax/parser/decl_struct.zed`, `zed/selfhost/stage1_driver/static_cli_args.zed`, `static_cli_args_aux.zed`, `lower_cli_args.zed`, `zed/prelude/cli_args*.zed`):**
   - Attaches `@opt(...)` / `@positional` (or postfix `with opt(...)` / `with positional(...)`) directly to fields of `struct Opts` and marks `main(m: MainArgs, opts: Opts) -> int` with `@cli(prog:, summary:)` (resolving `Opts` from `main`'s 2nd parameter, inferring `takesArg` from non-`bool` types, `default` from `= expr`, and `required` from missing defaults, validating `requiredIf: [Opts.<field>::ref]` strictly against `@opt` fields of `Opts`), synthesizing `CliMainPlan` and deterministic `--help` text with zero runtime reflection.
2. **Shared 4-Binary Declarative `@cli` Schema Engine (`zed/selfhost/bins/cli_main_schemas.zed`, `cli_main_parsers.zed`, `cli_shell_parsers.zed`):**
   - Powers `zedc`, `zedc-cross`, `zedi`, and `zedsh` with strict zero-leak tree-shaken option isolation (`zedc_host_cli_schema`, `zedc_cross_cli_schema`, `zedi_cli_schema`, `zedsh_cli_schema`; verified by `w215_02_bins_cli_args_migration_rtg_tests.zed`).
   - Supports `--long`, `--key=val`, `--key val`, short flags and **bundled short-flag stacking** (e.g., `-vd`, `-il`, `-cstn` clusters in `step_short`, plus attached value forms `-o=out` / `-oout`), `--` positional terminator, `stop_at_first_positional`, auto-rendered `--help` (`cli_render_schema_help`), and fail-closed usage exit code `2` (`#cliErr(2, msg)`).
3. **Application CLI Builder (`zed/lib/cli/args.zed`) + Proleptic Gregorian ISO 8601 / RFC 3339 Dates (`zed/lib/time/iso8601_rfc3339.zed`):**
   - Schema builders: `cli_spec_new`, `cli_add_flag`, `cli_add_option`, `cli_add_positional`, `cli_add_repeatable_positional`, `cli_parse`, `cli_render_help`.
   - Typed extractors (`cli_has_flag`, `cli_wants_help`, `cli_positionals`, `cli_get_str`, `cli_get_int`, `cli_get_f64`) with fail-closed `CliErr = #unknownFlag | #missingValue | #duplicateFlag | #invalidValue | #missingRequired | #unexpectedPositional`.
   - Pairs directly with zero-float calendar-validated ISO 8601 / RFC 3339 parsing (`parse_iso_date` -> `CivilDate | TimeErr`, `parse_rfc3339` -> `Rfc3339Timestamp | TimeErr`, `parse_iso_duration` -> `IsoDuration | TimeErr`, `format_iso_date`, `format_rfc3339`) and ranged `int[lo..=hi]` domain checks.
4. **`libzed::sys::cli` (`src/sys/cli.zed` in `ZedPL/libzed`):**
   - Declarative `CommandSpec` with `FlagSpec` (`#boolFlag | #valueFlag | #multiFlag`), subcommands, SymSpell typo suggestions (`CliError = #unknownFlag(flag:, suggestion:) | #missingValue(flag:) | #unexpectedValue(flag:) | #unknownCommand(cmd:, suggestion:)`), and `parse_cli` / `cli_has_flag` / `cli_get_value` / `cli_get_multi`.

<pre><code>PortCaps = [];

<b>import</b> cli.args.{
    cli_add_flag,
    cli_add_option,
    cli_add_repeatable_positional,
    cli_get_int,
    cli_get_str,
    cli_has_flag,
    cli_parse,
    cli_positionals,
    cli_render_help,
    cli_spec_new,
    cli_wants_help,
};
<b>import</b> time.iso8601_rfc3339.{parse_iso_date};

build_cli_spec() = cli_spec_new("zed-tool", "Process dated inputs deterministically")
    .cli_add_flag("compact", "c", "Compact output")
    .cli_add_flag("strict", "s", "Strict validation")
    .cli_add_flag("trace", "t", "Trace steps")
    .cli_add_flag("dry-run", "n", "Do not write files")
    .cli_add_option("since", "d", "YYYY-MM-DD", "2026-01-01", <b>false</b>, "ISO 8601 start date")
    .cli_add_option("jobs", "j", "N", "4", <b>false</b>, "Worker count")
    .cli_add_repeatable_positional("FILES", <b>true</b>, "Input file paths");

<i>/// Accepts stacked short flags (e.g. `-cstn`), ISO 8601 `--since`, and repeatable positionals.</i>
parse_tool_args(argv: [<b>Utf8String</b>]) -&gt; <b>Utf8String</b> {
    spec = build_cli_spec();
    <b>match</b> cli_parse(spec, argv) {
        <b>#unknownFlag</b> -&gt; "error: unknown flag",
        <b>#missingValue</b> -&gt; "error: missing value",
        <b>#duplicateFlag</b> -&gt; "error: duplicate flag",
        <b>#invalidValue</b> -&gt; "error: invalid value",
        <b>#missingRequired</b> -&gt; "error: missing required argument",
        <b>#unexpectedPositional</b> -&gt; "error: unexpected positional",
        parsed -&gt; <b>if</b> cli_wants_help(parsed) {
            cli_render_help(spec)
        } <b>else</b> {
            raw_date = cli_get_str(parsed, "since") <b>else</b> _ -&gt; <b><i>@sentinel</i></b> "";
            date_ok = !(parse_iso_date(raw_date) is <b>#invalidInput</b> | <b>#unexpectedEof</b> | <b>#outOfBounds</b> | <b>#overflow</b>);
            jobs = cli_get_int(parsed, "jobs") <b>else</b> _ -&gt; <b><i>@sentinel</i></b> 4;
            stacked = cli_has_flag(parsed, "compact") &amp;&amp; cli_has_flag(parsed, "strict");
            files = cli_positionals(parsed);
            <b>if</b> date_ok &amp;&amp; stacked &amp;&amp; jobs &gt; 0 &amp;&amp; files.len &gt; 0 {
                files[0] <b>else</b> <b>#outOfBounds</b> -&gt; <b><i>@sentinel</i></b> ""
            } <b>else</b> { "" }
        },
    }
}</code></pre>
