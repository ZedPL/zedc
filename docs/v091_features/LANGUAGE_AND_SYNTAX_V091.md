# Zed `v0.9.1` Language, Syntax, Packed Layouts, FFI, and CLI Reference

This document specifies the shipped `v0.9.1` surface grammar, Option A packed primitive and Hurwitz arrays, word-granularity `@dense [T]` bit-packing, zero-copy `@borrowed` slice FFI, monomorphized user generics, `RC == 1` auto swap-out, explicit SIMD lowering, and declarative CLI parsing in [`ZedPL/zedc`](https://github.com/ZedPL/zedc) and [`ZedPL/libzed`](https://github.com/ZedPL/libzed).

- **Website & Docs:** <https://zedpl.org/>
- **Wiki Quick-Start:** [Language Features (`v0.9.1`)](../wiki/Language-Features-v091.md)
- **Related `v0.9.1` Guides:** [Concurrency, Blocking, and Reactive Systems](./CONCURRENCY_BLOCKING_AND_REACTIVE.md) | [Networking, Persistence, and `zedqlite`](./NET_PERSISTENCE_AND_ZEDQLITE.md)
- **Normative Specs:** [`design/02-lexical-and-syntax/02-grammar-and-surface.md`](../../design/02-lexical-and-syntax/02-grammar-and-surface.md) | [`design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md`](../../design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md) | [`design/05-compilation-and-runtime/06-ffi-and-interoperability.md`](../../design/05-compilation-and-runtime/06-ffi-and-interoperability.md)

## 1. Final `v0.9.1` Surface Grammar

Zed `v0.9.1` finalizes three fail-closed grammar rules enforced uniformly across the PEG grammar (`zed/grammar/syntax.peg`), self-hosted parser, LSP quick-fix engine (`zed/selfhost/lsp/quickfix.zed`), TextMate grammar (`editors/textmate/`), and VS Code extension (`zed/tooling/vscode_ext/`).

### 1.1 Mandatory Leading Dot on `initial .acc` Loop Fields (`E_SYN_UNDOTTED_FIELD_REF`)

Inside any `loop` declaring a dot-exposed state field (`initial .acc = e0;`), **every** read (`.acc`, `while .acc < n;`), next-state write (`.acc' = ...;` at loop top level and inside nested `if`/`match` branches), and mutating method call (`.acc*.push(v);`) targeting that field must carry the explicit leading `.` prefix (`DotFieldRef = '.' Name` in `Primary`, plus `.Name` in `BindTarget`).

- Undotted references (`acc`, `acc'`, `acc*.push(v)`) to an `initial .acc` field fail closed with **`E_SYN_UNDOTTED_FIELD_REF`** and an automated `FormatOnly` LSP quick-fix inserting `.`.
- Private non-dotted loop locals (`initial tmp = 0;`) continue to use bare `tmp` and `tmp'`.
- Member accesses (`r.acc`, `r?.acc`, `r*.acc()`) and record or named-argument labels (`acc: v`) are unaffected.

### 1.2 Hard Error on Stray Semicolons & Non-Bound `if`/`for` (`E_SYN_EMPTY_STMT`)

Zed has no empty-statement AST node. Any stray `;` fails closed at parse time with **`E_SYN_EMPTY_STMT`** (*"stray empty statement `;` is not allowed"*) and a verified `FormatOnly` quick-fix deleting the stray `;`:

| Context | Rule in `v0.9.1` | Example |
| --- | --- | --- |
| Non-bound `if` statement | **No trailing `;`** (`E_SYN_EMPTY_STMT` if present) | `if cond { .acc' = .acc + 1; }` |
| Non-bound `for` statement | **No trailing `;`** (`E_SYN_EMPTY_STMT` if present) | `for x in xs { .out*.push(x); }` |
| Bound / expression `if`, `for`, `match`, `loop` | **Mandatory trailing `;`** | `v = if cond { 1 } else { 2 };` |
| Brace-less expression `if` | Symmetric `if c then a else b` (mandatory `else`, `E_IF_THEN_MISSING_ELSE`, `E_MIXED_IF_BRANCH_FORM`) | `sign = if x < 0 then -1 else 1;` |
| Braced declarations (`struct`, `interface`, braced `f(x) { ... }`) | End at `}` (**no trailing `;`**) | `struct Point { x: f64, y: f64 }` |
| Stray `;` or double `;;` | Hard error **`E_SYN_EMPTY_STMT`** | `{ ; x = 1; }`, `x = 1;;` |
| Redundant trailing record / `return` in block | Advisory **`W_REDUNDANT_BLOCK_RETURN`** with `BehaviorPreserving` quick-fix | `{ x = 1; { a: x } }` -> `{ x = 1; .a = x; }` |

### 1.3 Runnable `v0.9.1` Grammar Example

```zed
PortCaps = [];

/// Computes the sum of positive integers and collects them using final v0.9.1 syntax.
sum_positives(xs: [int]) -> { total: int, kept: [int] } = loop i {
    initial .total = 0;
    initial .kept: [int] = [];
    while i < xs.len;
    v = xs[i] else #outOfBounds -> @sentinel 0;
    if v > 0 {
        .total' = .total + v;
        .kept*.push(v);
    }
};
```

Automated migration from pre-`v0.9.1` syntax is provided by `scripts/codemod_v091_grammar.py` and the LSP code actions in `zed/selfhost/lsp/quickfix.zed`.

---

## 2. Packed Unboxed Arrays, Hurwitz Algebras, and `@dense [T]`

Zed `v0.9.1` unifies flat unboxed array storage across all fixed-width primitives, all three higher Hurwitz normed division algebras, `@unboxed` structs, and opt-in word-aligned `@dense [T]` bit-packed arrays (`zed/selfhost/check/pillars/packed_layout.zed`, `zed/prelude/rt_core/abi_layout.zed`, `zed/prelude/rt_core/rt_packed_prim.zed`, `zed/prelude/rt_core/rt_packed_hurwitz.zed`, `zed/prelude/rt_core/rt_packed_dense.zed`).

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

Zed `v0.9.1` exposes zero-copy foreign buffer passing through the `@borrowed` parameter annotation on `@foreign("c", ...)` declarations (`zed/selfhost/check/borrowed_ffi/borrowed_slice_ffi.zed`, `zed/selfhost/check/pillars/borrowed_dense_ffi.zed`, `zed/selfhost/codegen/pillar_ffi_abi.zed`, `zed/selfhost/zedc_full/boot_dense_borrow.zed`). Rather than exposing raw unsized pointers via a user-level `.asPtr()` method, the compiler verifies loan lifetimes statically and lowers `@borrowed` parameters directly to read-only C slice pairs via `s1_bytes_borrowed_ptr`/`s1_bytes_borrowed_len` and `s1_arr_borrowed_ptr`/`s1_arr_borrowed_len` (and in pure-Zed ECS stores, `BorrowedSlice` via `store_borrowed_slice` in `zed/prelude/rt_core/rt_ecs_packed_store.zed`):

- **Contiguous primitives, Hurwitz algebras, `Bytes`, `Utf8String`, and `@unboxed [T]`:** Lower to `(const T *ptr, size_t len)` with zero heap copies (`0` copies on flat buffers; wide-trie views auto-flatten once).
- **Opt-in `@dense [T]`:** Lowers strictly to raw bytes `(const uint8_t *ptr, size_t byte_len)` where `byte_len == (len * W + 7) >> 3` (private word padding and guard word excluded; trailing logical bits `0`). Attempting to borrow `@dense [T]` as a typed element pointer `(const T *, size_t)` fails closed at compile time with **`E_DENSE_ELEM_PTR_BORROW`**.
- **Static safety diagnostics:** `E_FFI_BORROWED_MUTATION`, `E_FFI_BORROWED_ESCAPE`, `E_FFI_BORROWED_LIFETIME`, `E_FFI_BORROWED_ALIAS`, `E_FFI_BORROWED_NON_CONTIGUOUS`, `E_FFI_BORROWED_ALIGN_BOUNDS`, `E_FFI_BORROWED_RC_DRIFT`, and `E_FFI_BORROWED_INVALID_SIG`.
- **Unique out-buffer pattern:** Foreign kernels producing output buffers never mutate a borrowed input; the bridge allocates a fresh `rc == 1` output buffer so subsequent Zed code reuses it in place under Perceus.

```zed
@foreign("libmath_kern", "f32_dot")
f32_dot(@borrowed a: [f32], @borrowed b: [f32]) -> f32 with commutes(#all);

@foreign("libquant_kern", "unpack_fp4_dot")
unpack_fp4_dot(@borrowed w: @dense [f4], n: u64, @borrowed x: [f32]) -> f32 with commutes(#all);
```

### 3.2 Monomorphized User Generic Structs (`Handle(T)`, `Assets(T)`)

User-defined generic structs and functions are monomorphized with full layout propagation (`zed/selfhost/check/pillars/mono_types.zed`, `zed/selfhost/check/pillars/monomorph.zed`):

- Supports parameterized structs such as `struct Handle(T)`, `struct Assets(T)`, and `@unboxed struct Pair(A, B)`, propagating packed primitive, Hurwitz, `@dense`, and `@unboxed` field layouts into each concrete instantiation.
- Enforces finite-subterm termination (`MONO_MAX_DEPTH = 16`) with fail-closed diagnostics: `E_GENERIC_UNKNOWN`, `E_GENERIC_ARITY`, `E_GENERIC_CYCLE`, `E_GENERIC_NONFINITE`, `E_GENERIC_UNBOUND_PARAM`, `E_GENERIC_DENSE_ARG`, and `E_GENERIC_UNBOXED_REJECT`.

```zed
PortCaps = [];

struct Handle(T) { id: int, generation: int }

struct Assets(T) { items: [T], generations: [int] }
```

### 3.3 Nested Container `RC == 1` Auto Swap-Out (`cs[c]*.method(...)`)

Mutating an element inside a nested container via `cs[c]*.push(x)` (or `s.cs[c]*.method(args)`) would naively bump the inner element's refcount to `2` during indexing, defeating Perceus in-place reuse. `zed/selfhost/check/swapout/auto_swapout_plan.zed` statically verifies four fail-closed preconditions before lowering to `s1_arr_take_slot` / `s1_arr_put_slot` / `s1_arr_restore_slot`:

1. The container root is a loop `initial` state variable (not a module global; `#nonLoopState`).
2. The root is not free in any method argument or inner index expression (`#aliasedArg`, `#aliasedIndex`).
3. The invoked mutating method is either `#infallible` or `#fallibleRestitutable` (`OutcomeDisjointRestitution`, formally proved in Lean 4; `#unrestorableErr` rejects opaque fallible calls).
4. The slot element is an RC-managed heap type (`#array`, `#boxedStruct`, `#map`, `#set`, `#bytes`, `#utf8String`, `#rcBox`).

```zed
PortCaps = [];

append_bucket(buckets: [[int]], idx: int, val: int) -> [[int]] = loop step {
    initial .cs = buckets;
    while step < 1;
    if idx >= 0 && idx < .cs.len {
        .cs[idx]*.push(val);
    }
}.cs;
```

### 3.4 Explicit SIMD Lowering Across Backends

Contiguous packed arrays (`[f32]`, `[f64]`, `[u8]`) vectorize across all native and WebAssembly backends without C intrinsics:

| Backend | Vector Widths & Key Passes | Source Files |
| --- | --- | --- |
| **AArch64 (NEON)** | `f32x4` (`.4S`: `FADD`, `FSUB`, `FMUL`, `FDIV`, `@approx`-gated `FMLA`, `DUP`, `FADDP`, `LDP Q`/`STP Q` 8-`f32` pair transfers) | `zed/backend/arm64_full/arm64_neon_f32x4.zed`, `arm64_neon_f32x4_loop_vec.zed` |
| **x86-64 (AVX2 / FMA3 / AVX-512 SWAR)** | `f32x8`, `f64x4`, byte counts, reductions, `@approx`-gated `vfmadd213sd`/`vfmadd231pd` (strict non-contracting IEEE-754 verified by `x64_avx2_nc_verify.zed`) | `zed/backend/x64_full/x64_avx2_f32x8.zed`, `x64_avx2_f32x8_loop_vec.zed`, `x64_avx2_fma_autovec.zed`, `avx512_swar.zed` |
| **RISC-V (RV64GCV / RVV)** | Vector `e32`/`e64` FP & integer encoding and RVV peephole optimization | `zed/backend/riscv64_full/encode_fp_rvv.zed`, `peephole_rvv.zed` |
| **WebAssembly (SIMD128)** | `v128` `f32x4` / `f64x2` / byte vectorization & loop transforms | `zed/backend/wasm_full/wasm_simd128_f32x4.zed`, `wasm_simd128_f64x2_vec.zed` |

Every SIMD pass skips `@cryptosafe` functions verbatim (`#cryptosafeSkipped`) and enforces strict IEEE-754 non-contraction unless `@approx` is explicitly in scope (`#strictFpContractForbidden`).

---

## 4. Declarative CLI Argument Parsing on `main(m: MainArgs)`

In `v0.9.1`, executable programs enter at `main(m: MainArgs) -> int`, receiving command-line arguments explicitly via `m.args: [Utf8String]` (`design/03-core-calculus-and-semantics/06-ports-capabilities-and-units.md` §6.6). A compiler-level `@cli(...)` attribute macro on `main` is **not** part of the `v0.9.1` surface grammar (`zed/grammar/syntax.peg`); instead, `zedc` and `libzed` ship two pure, deterministic (`PortCaps = []`) declarative CLI schema parsers:

1. **`zed/lib/cli/args.zed` (in `ZedPL/zedc`):**
   - Schema builders: `cli_spec_new`, `cli_add_flag`, `cli_add_option`, `cli_add_positional`, `cli_add_repeatable_positional` (single repeatable `[Utf8String]` positional collector).
   - Supports `--flag`, `--key=val`, `--key val`, short flags and bundled short stacks (`-vd`, `-vh`), `--` positional terminator, defaults, `required: bool`, and auto-generated `--help` via `cli_render_help(spec)`.
   - Typed extractors (`cli_has_flag`, `cli_wants_help`, `cli_positionals`, `cli_get_str`, `cli_get_int`, `cli_get_f64`) with fail-closed `CliErr = #unknownFlag | #missingValue | #duplicateFlag | #invalidValue | #missingRequired | #unexpectedPositional`.
   - Combine with `zed/lib/time/iso8601_rfc3339.zed` for strict calendar-validated ISO 8601 dates and ranged `int[lo..=hi]` checks for domain-bounded arguments.
2. **`libzed::sys::cli` (`src/sys/cli.zed` in `ZedPL/libzed`):**
   - Declarative `CommandSpec` with `FlagSpec` (`#boolFlag | #valueFlag | #multiFlag`), subcommands, SymSpell typo suggestions (`CliError = #unknownFlag(flag:, suggestion:) | #missingValue(flag:) | #unexpectedValue(flag:) | #unknownCommand(cmd:, suggestion:)`), and `parse_cli` / `cli_has_flag` / `cli_get_value` / `cli_get_multi`.

```zed
PortCaps = [];

import cli.args.{
    CliErr,
    CliParsed,
    cli_add_flag,
    cli_add_option,
    cli_add_repeatable_positional,
    cli_get_int,
    cli_has_flag,
    cli_parse,
    cli_positionals,
    cli_render_help,
    cli_spec_new,
    cli_wants_help,
};

build_cli_spec() = cli_spec_new("zed-tool", "Process input files deterministically")
    .cli_add_flag("verbose", "v", "Enable verbose output")
    .cli_add_option("jobs", "j", "N", "4", false, "Worker count")
    .cli_add_repeatable_positional("FILES", true, "Input file paths");

parse_tool_args(argv: [Utf8String]) -> Utf8String {
    spec = build_cli_spec();
    match cli_parse(spec, argv) {
        #unknownFlag -> "error: unknown flag",
        #missingValue -> "error: missing value",
        #duplicateFlag -> "error: duplicate flag",
        #invalidValue -> "error: invalid value",
        #missingRequired -> "error: missing required argument",
        #unexpectedPositional -> "error: unexpected positional",
        parsed -> if cli_wants_help(parsed) {
            cli_render_help(spec)
        } else {
            verbose = cli_has_flag(parsed, "verbose");
            jobs = cli_get_int(parsed, "jobs") else _ -> @sentinel 4;
            files = cli_positionals(parsed);
            if verbose && jobs > 0 && files.len > 0 { files[0] else #outOfBounds -> "" } else { "" }
        },
    }
}
```
