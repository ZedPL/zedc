# Language Features

Quick-start wiki reference for Zed's canonical syntax, `::` / `sym::ref` uninvoked symbol quoting, linear `mustConsume`/`onAbort`, declarative `@cli(...)` annotations, cross-OS `fs_stat`/`fs_list_dir_with_meta`, packed array layouts, `@dense [T]` bit-packing, zero-copy `@borrowed` FFI, generics, auto swap-out, SIMD, BiMaps/`KeyPath`/`#remap`, `linalg`/`Tensor`/Gauss-Kronrod, `mix` staging & `compile(...)`, `with store(...)`, and `taint(#clean)` + `@sanitizer`. For full ABI layouts, invariants, and diagnostic catalogs, see [`LANGUAGE_AND_SYNTAX_V091.md`](../v091_features/LANGUAGE_AND_SYNTAX_V091.md).

- **Related Wiki Pages:** [Concurrency and Blocking](./Concurrency-and-Blocking.md) | [Networking and Persistence](./Networking-and-Persistence.md) | [Architecture and Packaging](./Architecture-and-Packaging.md)
- **Ecosystem:** <https://zedpl.org/> | [`ZedPL/zedc`](https://github.com/ZedPL/zedc) | [`ZedPL/libzed`](https://github.com/ZedPL/libzed) | [`ZedPL/libzed-framework`](https://github.com/ZedPL/libzed-framework)

## 1. Canonical Surface Grammar, `sym::ref`, & Linear `mustConsume`/`onAbort` Checklist

1. **Always prefix `initial .acc` loop fields with `.`:** Every read (`.acc`, `while .acc < n;`), next-state write (`.acc' = ...;`), and mutating call (`.acc*.push(x);`) requires `.` (`E_SYN_UNDOTTED_FIELD_REF`).
2. **Never put `;` after non-bound `if` or `for` statements:** Trailing `;` on statement-position `if { ... }` or `for ... { ... }`, or any stray `;` / `;;`, is a hard parse error (`E_SYN_EMPTY_STMT`).
3. **Keep `;` on bound/expression forms:** `x = if c { 1 } else { 2 };` and `s = loop { ... };` always terminate with `;`.
4. **Use named arguments for struct constructors:** `Point(x: 1.0, y: 2.0)` or punned `Point(x:, y:)`.
5. **Use `::` for facets, provenance, reflection, and `sym::ref` uninvoked symbol quoting:** `main::files`, `f::blocking`, `x::keypath`, `x::origin`, `f::zir`, and first-class `sym::ref` (`mod.f::ref`, `Type.method::ref`, `Struct.field::ref`; checked by `infer_sym_ref.zed` and lowered by `lower_sym_ref.zed` with exact static type and zero eager evaluation).
6. **Enforce linear resource consumption with `mustConsume` & `onAbort`:** Annotate handles/transactions with `with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)` (+ optional `hint: "..."`) and `with onAbort(onAbort::ref)` — verified workspace-wide by `static_must_consume*.zed` and lowered by `lower_must_consume.zed` (`E_UNCONSUMED_RESOURCE` on any dropped or double-consumed path).

<pre><code>PortCaps = [];

count_above(xs: [<b>int</b>], limit: <b>int</b>) -&gt; <b>int</b> = <b>loop</b> i {
    <b>initial</b> .acc = 0;
    <b>while</b> i &lt; xs.len;
    v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; <b><i>@sentinel</i></b> 0;
    <b>if</b> v &gt; limit {
        .acc' = .acc + 1;
    }
}.acc;</code></pre>

## 2. Choosing an Array Layout

| Need | Type Syntax | Storage | Best For |
| --- | --- | --- | --- |
| Fast byte-addressable flags / small ints | `[bool]`, `[f4]`, `[int[0..=255]]` | `1 B` flat (Option A default) | Hot loops, SIMD, typed C FFI |
| Standard numeric vectors | `[f32]`, `[f64]`, `[i32]`, `[i64]` | `4 B` / `8 B` flat | NEON `f32x4`, AVX2 `f32x8`, RVV `e32`, WASM SIMD128 |
| Higher division algebras | `[complex(f64)]`, `[quat(f32)]`, `[oct(f64)]` | Contiguous AoS (`16 B` / `16 B` / `64 B`) | Signal processing, 3D kinematics, Cayley-Dickson math |
| Memory-minimal bit arrays | `@dense [bool]`, `@dense [f4]`, `@dense [int[0..=7]]` | Exact `W`-bit word-aligned (`+1` guard word if non-pow2) | Quantized ML weights, bitsets, compact tables |
| Inline value structs | `@unboxed struct Vec3 { x: f32, y: f32, z: f32 }` in `[Vec3]` | Flat AoS (`12 B`, `0` per-element RC) | Geometry, ECS components, zero-copy FFI |

## 3. Zero-Copy `@borrowed` FFI, Generics, Auto Swap-Out, Cross-OS FS Meta, & Taint Security

- **Zero-copy FFI:** Annotate read-only C slice parameters with `@borrowed` on `@foreign("c", ...)` declarations (`(const T *ptr, size_t len)` for flat arrays; raw `(const uint8_t *ptr, size_t byte_len)` for `@dense [T]`, with `E_DENSE_ELEM_PTR_BORROW` rejecting typed element pointers).
- **Monomorphized generics:** Define `struct Handle(T)` or `struct Assets(T)` and instantiate with concrete types (`MONO_MAX_DEPTH = 16`, layout-propagated).
- **Auto swap-out:** Write `.buckets[i]*.push(v);` inside a `loop` on `initial .buckets` state — the compiler statically verifies zero aliasing and lowers to linear `s1_arr_take_slot` / `s1_arr_put_slot` / `s1_arr_restore_slot` with `RC == 1` in-place reuse.
- **Cross-OS pure-RT file metadata (`fs_stat`, `fs_lstat`, `fs_list_dir_with_meta`):** Built-in `fs_stat`/`fs_lstat` (`FileMeta`) and `fs_list_dir_with_meta` (`[DirEntryMeta]`) decode native OS metadata buffers with zero `libc` (`lower_fs_meta.zed`, `s1_gap_fs_meta*.zed`) across Linux x86-64/ARM64/RV64, macOS, Windows, and WASI Preview 1, returning fail-closed `#notFound | #permissionDenied | #ioError`.
- **BiMaps, `KeyPath`, `#remap`, & Numerics:** Bijective `{ k <-> v }` maps, `::keypath` / `::origin` provenance, `as`/`into` `#reindex` remaps, Platform `libzed::linalg` (`lu_factor`, `cholesky_factor`, `qr`, `eigen`) + Framework `libzed_framework::tensor` (AD, quant, DLPack v1), and adaptive `G7, K15` Gauss-Kronrod quadrature (`gk15_panel`, `gk15_integrate`).
- **Staging, `with store(...)`, & SQLi `taint(#clean)` / `@sanitizer`:** Universal `S0` partial evaluation (`mix`) + `::zir`/`::shape` + hygienic `compile(...)` replace `@comptime`/`@specialize` and `@macro`/`quote`; DB-backed `with store(...)` lowers Map lookups to `s1_gap_store.zed`; and `with taint(#user | #untrusted | #secret | #clean)` + auditable `@sanitizer` statically block SQLi/XSS sinks (`E_TAINT_PARAM_VIOLATION` / `E_TAINT_RETURN_VIOLATION`).

## 4. Declarative `@opt` / `@positional` Struct Facets, `@cli` on `main`, & ISO 8601 Dates

Executable programs declare CLI schemas directly on an options `struct` using field-level `@opt(...)` / `@positional` (or postfix `with opt(...)` / `with positional(...)`) facets—inferring `takesArg` from non-`bool` types, defaults from `= expr`, `required` from missing defaults, and checking `requiredIf: [Opts.<field>::ref]` statically—and attach `@cli(prog:, summary:)` to `main(m: MainArgs, opts: Opts) -> int` (`zed/selfhost/stage1_driver/static_cli_args.zed`, `lower_cli_args.zed`, `zed/prelude/cli_args*.zed`), alongside the shared 4-binary schema engine (`zed/selfhost/bins/cli_main_schemas.zed`), `zed/lib/cli/args.zed`, or `libzed::sys::cli` (`CommandSpec`, `FlagSpec`, SymSpell hints) — supporting bundled short-flag stacking (`-vd`, `-cstn`), `--` terminators, exit code `2` errors, and proleptic Gregorian ISO 8601 / RFC 3339 date parsing (`parse_iso_date`, `parse_rfc3339`, `parse_iso_duration` in `zed/lib/time/iso8601_rfc3339.zed`).
