# Language Features

Quick-start wiki reference for Zed's canonical syntax, `::` / `sym::ref` queries, packed array layouts, `@dense [T]` bit-packing, zero-copy `@borrowed` FFI, generics, auto swap-out, SIMD, BiMaps/`KeyPath`/`#remap`, `Tensor`/Gauss-Kronrod, `mix` staging & `compile(...)`, `taint` + `@sanitizer`, and declarative CLI parsing. For full ABI layouts, invariants, and diagnostic catalogs, see [`LANGUAGE_AND_SYNTAX_V091.md`](../v091_features/LANGUAGE_AND_SYNTAX_V091.md).

- **Related Wiki Pages:** [Concurrency and Blocking](./Concurrency-and-Blocking.md) | [Networking and Persistence](./Networking-and-Persistence.md)
- **Ecosystem:** <https://zedpl.org/> | [`ZedPL/zedc`](https://github.com/ZedPL/zedc) | [`ZedPL/libzed`](https://github.com/ZedPL/libzed)

## 1. Canonical Surface Grammar & `sym::ref` Checklist

1. **Always prefix `initial .acc` loop fields with `.`:** Every read (`.acc`, `while .acc < n;`), next-state write (`.acc' = ...;`), and mutating call (`.acc*.push(x);`) requires `.` (`E_SYN_UNDOTTED_FIELD_REF`).
2. **Never put `;` after non-bound `if` or `for` statements:** Trailing `;` on statement-position `if { ... }` or `for ... { ... }`, or any stray `;` / `;;`, is a hard parse error (`E_SYN_EMPTY_STMT`).
3. **Keep `;` on bound/expression forms:** `x = if c { 1 } else { 2 };` and `s = loop { ... };` always terminate with `;`.
4. **Use named arguments for struct constructors:** `Point(x: 1.0, y: 2.0)` or punned `Point(x:, y:)`.
5. **Use `::` for facets, provenance, reflection, and `sym::ref` symbol quoting:** `main::files`, `f::blocking`, `x::keypath`, `x::origin`, `f::zir`, `sym::ref`.
6. **Quote linear resource consumers with `sym::ref`:** Use `with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)` (+ optional `hint: "..."`) and `with onAbort(onAbort::ref)` — `sym::ref` (`mod.f::ref`, `Type.method::ref`, `Struct.field::ref`) carries the exact static type without eager evaluation.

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

## 3. Zero-Copy `@borrowed` FFI, Generics, Auto Swap-Out, & Collections

- **Zero-copy FFI:** Annotate read-only C slice parameters with `@borrowed` on `@foreign("c", ...)` declarations (`(const T *ptr, size_t len)` for flat arrays; raw `(const uint8_t *ptr, size_t byte_len)` for `@dense [T]`, with `E_DENSE_ELEM_PTR_BORROW` rejecting typed element pointers).
- **Monomorphized generics:** Define `struct Handle(T)` or `struct Assets(T)` and instantiate with concrete types (`MONO_MAX_DEPTH = 16`, layout-propagated).
- **Auto swap-out:** Write `.buckets[i]*.push(v);` inside a `loop` on `initial .buckets` state — the compiler statically verifies zero aliasing and lowers to linear `s1_arr_take_slot` / `s1_arr_put_slot` / `s1_arr_restore_slot` with `RC == 1` in-place reuse.
- **BiMaps, `KeyPath`, `#remap`, & Numerics:** Bijective `{ k <-> v }` maps, `::keypath` / `::origin` provenance, `as`/`into` `#reindex` remaps, `libzed::tensor` (`lu_factor`, `cholesky_factor`, `qr`, `eigen`, AD, DLPack v1), and adaptive `G7, K15` Gauss-Kronrod quadrature (`gk15_panel`, `gk15_integrate`).
- **Staging & Taint Security:** Universal `S0` partial evaluation (`mix`) + `::zir`/`::shape` + hygienic `compile(...)` replace `@comptime`/`@specialize` and `@macro`/`quote`; `with taint(#user | #secret | #clean)` + auditable `@sanitizer` enforce taint noninterference statically.

## 4. Declarative CLI Parsing & ISO 8601 Dates

`main(m: MainArgs) -> int` receives arguments in `m.args: [Utf8String]`. All four standalone toolchain binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`) parse via the shared declarative `@cli` schema engine (`zed/selfhost/bins/cli_main_schemas.zed`), while applications use `zed/lib/cli/args.zed` (`cli_spec_new`, `cli_add_flag`, `cli_add_option`, `cli_add_repeatable_positional`, `cli_parse`, `cli_render_help`) or `libzed::sys::cli` (`CommandSpec`, `FlagSpec`, SymSpell hints) — supporting bundled short-flag stacking (`-vd`, `-cstn`), `--` terminators, auto `--help`, exit code `2` errors, and proleptic Gregorian ISO 8601 / RFC 3339 date parsing (`parse_iso_date`, `parse_rfc3339`, `parse_iso_duration` in `zed/lib/time/iso8601_rfc3339.zed`).
