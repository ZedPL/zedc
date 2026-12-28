# Language Features (`v0.9.1`)

Quick-start wiki reference for Zed `v0.9.1` syntax, packed array layouts, zero-copy FFI, generics, auto swap-out, SIMD, and declarative CLI parsing. For full ABI layouts, invariants, and diagnostic catalogs, see [`LANGUAGE_AND_SYNTAX_V091.md`](../v091_features/LANGUAGE_AND_SYNTAX_V091.md).

- **Related Wiki Pages:** [Concurrency and Blocking](./Concurrency-and-Blocking.md) | [Networking and Persistence](./Networking-and-Persistence.md)
- **Ecosystem:** <https://zedpl.org/> | [`ZedPL/zedc`](https://github.com/ZedPL/zedc) | [`ZedPL/libzed`](https://github.com/ZedPL/libzed)

## 1. `v0.9.1` Grammar Checklist

1. **Always prefix `initial .acc` loop fields with `.`:** Every read (`.acc`, `while .acc < n;`), next-state write (`.acc' = ...;`), and mutating call (`.acc*.push(x);`) requires `.` (`E_SYN_UNDOTTED_FIELD_REF`).
2. **Never put `;` after non-bound `if` or `for` statements:** Trailing `;` on statement-position `if { ... }` or `for ... { ... }`, or any stray `;` / `;;`, is a hard parse error (`E_SYN_EMPTY_STMT`).
3. **Keep `;` on bound/expression forms:** `x = if c { 1 } else { 2 };` and `s = loop { ... };` always terminate with `;`.
4. **Use named arguments for struct constructors:** `Point(x: 1.0, y: 2.0)` or punned `Point(x:, y:)`.

```zed
PortCaps = [];

count_above(xs: [int], limit: int) -> int = loop i {
    initial .acc = 0;
    while i < xs.len;
    v = xs[i] else #outOfBounds -> @sentinel 0;
    if v > limit {
        .acc' = .acc + 1;
    }
}.acc;
```

## 2. Choosing an Array Layout

| Need | Type Syntax | Storage | Best For |
| --- | --- | --- | --- |
| Fast byte-addressable flags / small ints | `[bool]`, `[f4]`, `[int[0..=255]]` | `1 B` flat (Option A default) | Hot loops, SIMD, typed C FFI |
| Standard numeric vectors | `[f32]`, `[f64]`, `[i32]`, `[i64]` | `4 B` / `8 B` flat | NEON `f32x4`, AVX2 `f32x8`, RVV, WASM SIMD128 |
| Higher division algebras | `[complex(f64)]`, `[quat(f32)]`, `[oct(f64)]` | Contiguous AoS (`16 B` / `16 B` / `64 B`) | Signal processing, 3D kinematics, Cayley-Dickson math |
| Memory-minimal bit arrays | `@dense [bool]`, `@dense [f4]`, `@dense [int[0..=7]]` | Exact `W`-bit word-aligned (`+1` guard word if non-pow2) | Quantized ML weights, bitsets, compact tables |
| Inline value structs | `@unboxed struct Vec3 { x: f32, y: f32, z: f32 }` in `[Vec3]` | Flat AoS (`12 B`, `0` per-element RC) | Geometry, ECS components, zero-copy FFI |

## 3. Zero-Copy `@borrowed` FFI, Generics & Auto Swap-Out

- **Zero-copy FFI:** Annotate read-only C slice parameters with `@borrowed` on `@foreign("c", ...)` declarations (`(const T *ptr, size_t len)` for flat arrays; raw `(const uint8_t *ptr, size_t byte_len)` for `@dense [T]`, with `E_DENSE_ELEM_PTR_BORROW` rejecting typed element pointers).
- **Monomorphized generics:** Define `struct Handle(T)` or `struct Assets(T)` and instantiate with concrete types (`MONO_MAX_DEPTH = 16`, layout-propagated).
- **Auto swap-out:** Write `.buckets[i]*.push(v);` inside a `loop` on `initial .buckets` state — the compiler statically verifies zero aliasing and lowers to linear `s1_arr_take_slot` / `s1_arr_put_slot` / `s1_arr_restore_slot` with `RC == 1` in-place reuse.

## 4. Declarative CLI Parsing

`main(m: MainArgs) -> int` receives arguments in `m.args: [Utf8String]`. Use `zed/lib/cli/args.zed` (`cli_spec_new`, `cli_add_flag`, `cli_add_option`, `cli_add_repeatable_positional`, `cli_parse`, `cli_render_help`) or `libzed::sys::cli` (`CommandSpec`, `FlagSpec`, `parse_cli` with SymSpell typo hints) for typed flags, bundled short options (`-vd`), `--` terminators, defaults, required checks, and auto `--help`.
