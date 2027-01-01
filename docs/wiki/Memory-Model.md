# Memory Model

> **Canonical Reference:** Synced with [`docs/MEMORY_MODEL.md`](../MEMORY_MODEL.md) in [`ZedPL/zedc`](https://github.com/ZedPL/zedc) · [zedpl.org](https://zedpl.org/) · [Wiki Home](https://github.com/ZedPL/zedc/wiki)

**Garbage-free, deterministic memory management without a borrow checker, tracing GC, or `libc` `malloc`/`free`.**

Zed ([zedpl.org](https://zedpl.org/) | [`ZedPL/zedc`](https://github.com/ZedPL/zedc)) builds its memory architecture on the **Perceus** exact reference-counting calculus and extends it with a compile-time **Unified Memory Plan (UMP)** enabled by two structural properties of the language: **zero value aliasing** (no mutable references, no interior mutability, and strict construction-rank acyclicity) and an **algebraic RVSDG intermediate representation** (`ZIR`).

Every technical claim, compiler pass, runtime symbol, and verification gate in this document maps directly to source files in `ZedPL/zedc`.

---

## 1. Canonical Perceus Foundation

Zed's baseline memory model is the **Perceus** reference-counting calculus introduced by Alex Reinking, Ningning Xie, Leonardo de Moura, and Daan Leijen in the Microsoft Research technical report:

- **Canonical Paper:** [*Perceus: Garbage Free Reference Counting with Reuse*](https://www.microsoft.com/en-us/research/wp-content/uploads/2020/11/perceus-tr-v1.pdf) (MSR-TR-2020-42; PLDI 2021, DOI `10.1145/3453483.3454032`).

Perceus is a *precise*, *garbage-free* reference-counting discipline implemented in Zed's ZIR planner (`zed/selfhost/zir/rc_model.zed`, `zed/selfhost/zir/rc_liveness.zed`, `zed/selfhost/zir/rc_insert.zed`, `zed/selfhost/zir/rc_borrow.zed`, `zed/selfhost/zir/rc_reuse.zed`, `zed/selfhost/zir/rc_verify.zed`) with six explicit RC operations (`RcOp` in `zed/selfhost/zir/rc_model.zed`):

| `RcOp` Variant | Role in Zed's Perceus Planner |
| --- | --- |
| `#dup(ValueId)` | Increments the reference count of a live heap or mixed value before a non-final use. |
| `#drop(ValueId)` | Decrements the reference count immediately at the exact last use; reclaims when `rc` reaches `0`. |
| `#tryReuse(ValueId, NodeId)` | Pairs a dying allocation's memory cell with a compatible subsequent allocation for in-place reuse. |
| `#restitute(ValueId, NodeId, SymId)` | Restores untouched ownership along a fallible error arm without a speculative pre-call `#dup`. |
| `#dismantleTake(ValueId, int, int, ValueId)` | Moves a field directly out of a dying aggregate without cloning it. |
| `#dropResidual(ValueId, int)` | Drops remaining un-taken slots of a dismantled aggregate and releases the shell. |

Three classical Perceus mechanisms form Zed's fail-closed floor:

1. **Precise Last-Use Drop Insertion (`zed/selfhost/zir/rc_liveness.zed`, `zed/selfhost/zir/rc_insert.zed`):** Backward liveness computes the exact program point where each owned value is last needed on every control-flow branch. Unused bindings are dropped immediately upon entering a branch where they are dead—never kept alive until the end of a lexical block.
2. **Drop Specialization & Iterative Reclamation (`zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed`):** When a unique (`rc == 1`) value is dropped, its children are reclaimed iteratively via `s1_rc_drop_iter` (preventing call-stack overflow on deep lists or trees), and specialized drop paths avoid redundant dynamic dispatch for known layouts.
3. **Reuse Analysis / Functional-But-In-Place (FBIP) (`zed/selfhost/zir/rc_reuse.zed`):** When a value dies at its last use and a later allocation in the same region requires a compatible layout, `run_module_reuse_pairing` replaces the `#drop` + allocation with `#tryReuse`. If `rc == 1` at runtime, the memory cell is overwritten in place with zero allocator traffic—turning pure functional updates (such as balanced tree rotations or record transforms) into in-place mutations.

```mermaid
flowchart LR
    A["Zed Source (Pure Values, No Aliasing)"] --> B["ZIR RVSDG + EdgeFacts (zed/selfhost/zir/)"]
    B --> C["Perceus Liveness, Borrow & Reuse (rc_liveness, rc_borrow, rc_reuse)"]
    C --> D["Unified Memory Plan & Beyond-Perceus Passes (ir_opt_*, opt/rc_specialize/)"]
    D --> E["Tiny-TCB Fail-Closed Verifiers (ir_validate, memory_plan_check, mop_verify)"]
    E --> F["Pure-Zed Native / Wasm Codegen + Zero-libc Slab Runtime (libzed_rt_pure.a)"]
```

---

## 2. Memory Safety Without a Borrow Checker, GC, or `malloc`/`free`

### Spatial and Temporal Safety Without Lifetime Annotations

Zed enforces both spatial and temporal memory safety statically and deterministically without requiring lifetime annotations (`'a`), borrow-checker fights, or a tracing garbage collector:

- **Zero Dangling Pointers & Zero Double-Frees:** Every heap object has an exact ownership count (`RcExact`: $\text{rc}(p) = \text{rootRefs}(E, p) + \text{heapRefs}(H, p)$), verified structurally by `zed/selfhost/zir/rc_verify.zed` and `ir_verify_no_interior_uaf` (`verify/lean/BorrowedInteriorPtrRcSound.lean`).
- **Construction-Rank Acyclicity (Zero Reference Cycles):** Zed has no mutable references and no interior mutability (`RefCell`/`IORef`). Every heap cell is constructed strictly after all children it points to (`HeapDAG`: $\forall p, c.\; \text{ChildEdge}(H, p, c) \implies c < p$, mechanized in `verify/lean/PerceusNoAliasStaticReuseSound.lean`). Reference cycles are impossible by construction, so Perceus never leaks cyclic graphs and never needs a backup cycle collector. Graph-shaped or cyclic domain data is modeled explicitly via arenas and generational ID tables (`design/05-compilation-and-runtime/01-zir-and-memory.md` §2.6).
- **Zero GC Pause Times:** There is no stop-the-world tracing phase, no mark/sweep heap traversal, and no nondeterministic finalizer queue. Memory reclamation cost is bounded and proportional only to the objects actually dying at that program point.

### Zero `libc` `malloc`/`free`: Pure-Zed Slab Allocator & Power-of-2 Page Pool

Compiled Zed binaries link against the pure-Zed Zero-C-Shim runtime (`libzed_rt_pure.a`), with **zero dependency on `libc` `malloc`/`free`**. Dynamic memory is managed directly over raw OS virtual memory syscalls (`__rt_sys_mmap`, `__rt_sys_munmap`, `__rt_syscall6`):

- **32-Byte Object Header (`zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed`):** Every mortal heap allocation returns `raw + 32` preceded by four 64-bit header words:
  - `ptr - 32`: `info` (small size-class index `1..7`, or rounded page-pool byte length for large objects).
  - `ptr - 24`: `Z13_HDR_MAGIC` (`6499034978852458307`) integrity tag checked under `ZED_RT_STRICT=1`.
  - `ptr - 16`: `rc` (`1` on fresh allocation; `-1` for immortal static constants).
  - `ptr - 8`: `S1RcHdr.meta` packing `(kind:3, aux12:12, hi48:48)` via `slab_meta_pack`.
- **7 Small Slab Size Classes (`s1_abi_slab_rc.zed`):** Payloads up to `1024 B` route to lock-free per-class freelists (`16`, `32`, `64`, `128`, `256`, `512`, `1024` bytes) carved from anonymous pages via `slab_carve_small`.
- **7 Power-of-2 Anonymous Page-Pool Buckets (`zed/prelude/rt_exports_s1_abi/s1_abi_slab_pool.zed`):** Larger buffers from `4 KiB` through `256 KiB` are rounded via `slab_pool_round_pow2` and pooled across 7 buckets (capped at `16 MiB` for `4 KiB` pages and `1 MiB`/bucket for `8..256 KiB`) before falling back to raw 4 KiB page-aligned `mmap`/`munmap`.

### Exact Last-Use Deallocation vs. Lexical Scope Exit & Tracing GC

In C++ and Rust (RAII / `Drop`), values stay alive until the closing `}` of their lexical scope unless manually moved or `drop()`ped. In Go, Java, and JavaScript (tracing GC), dead objects linger until the collector runs.

In Zed, **exact last-use deallocation** is a compile-time property: a value is freed—or its slab cell is immediately handed to `#tryReuse`—the instant its final use finishes, even mid-expression or at the top of a conditional branch. This minimizes peak resident set size (RSS) and maximizes L1/L2 cache reuse because freshly freed slots are immediately recycled while still hot in cache.

```mermaid
sequenceDiagram
    participant Code as Execution Timeline
    participant Zed as Zed (Exact Last-Use Perceus)
    participant RAII as C++ / Rust (Lexical RAII)
    participant GC as Go / Java / JS (Tracing GC)

    Code->>Zed: Allocate buffer A (rc = 1)
    Code->>RAII: Allocate buffer A
    Code->>GC: Allocate buffer A
    Code->>Zed: Final read of A -> immediate drop / in-place reuse
    Note over Zed: A is freed or reused NOW (min peak RSS)
    Code->>RAII: Final read of A (still held in scope)
    Code->>GC: Final read of A (unreachable, still resident)
    Code->>Zed: Heavy loop / allocate B (reuses A's hot cache line)
    Code->>RAII: Heavy loop / allocate B (A + B both live)
    Code->>GC: Heavy loop / allocate B (A + B both live)
    Code->>RAII: Scope exit "}" -> Drop A
    Code->>GC: Later GC cycle -> Mark & Sweep A (pause / overhead)
```

---

## 3. How Zed Extends & Tweaks Perceus Beyond the Simple Core

Classical Perceus (as in Koka and Lean 4) still emits runtime RC headers and dynamic `if rc == 1` checks on heap values. Zed treats classical Perceus as its **fallback floor** and systematically compiles away RC traffic, headers, and heap allocations via the **Unified Memory Plan (UMP)** (`docs/ZERO_ALIAS_BEYOND_PERCEUS_SPEC.md`, `design/05-compilation-and-runtime/10-unified-memory-plan.md`).

### 3.1 Static RC Elision via Zed's Strong Static Checker & IR Passes

| Extension | Implementation Path | Exact Runtime Benefit |
| --- | --- | --- |
| **Interprocedural Borrowed Parameters** | `zed/selfhost/zir/rc_borrow.zed`, `zed/selfhost/stage1_driver/ir_opt_rc_borrow_param.zed` | Greatest-fixpoint analysis identifies read-only, non-escaping RC parameters and elides matched caller `s1_rc_dup` + callee `s1_rc_drop`, saving $2k$ RC operations per call (`ZeroAliasBorrowInferSound.lean`). |
| **Borrowed ADT / Match Payloads** | `zed/selfhost/stage1_driver/ir_opt_adt_borrow_match.zed` | Elides redundant `s1_rc_dup(payload)` + `s1_rc_drop(payload)` pairs on ADT/tagged-union payload loads across read-only `match` arms whenever the outer ADT stays live and unmutated. |
| **Immortal / Static Constants (`rc = -1`)** | `zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed` (`slab_const_is_immortal_leaf`), `zabi_w101_perceus_boundary.zed` (`PERCEUS_RC_IMMORTAL = -1`), `REFCOUNT_FRAME = -1` | Constant literals and non-escaping stack closures carry `rc = -1`; `dup`/`drop` skip memory writes entirely (zero cache-line dirtying, zero atomic traffic). |
| **Scalar / Unboxed Layouts & SROA** | `zed/selfhost/zir/niche.zed`, `ir_opt_escape_sroa.zed`, `ir_opt_sroa_phi_analyze.zed`, `zed/selfhost/opt/interproc_sroa/` | Non-escaping structs, tuples, loop-carried records, and failure-as-data tagged unions (`NichedI64`, `NichedPtr`, `NichedF64`) dismantle directly into CPU registers with `0 B` heap and `0` RC ops. |
| **Region-Dominated Borrow & `Card == 1` Headerless Values** | `zed/selfhost/opt/rc_specialize/region_borrow.zed`, `card1_elision.zed` | Replaces $2K$ `dup`/`drop` pairs across dominated `ParFork`/`Gamma` read consumers with `0` interior RC ops, and strips the `S1RcHdr` (`16 -> 0 B`) on non-escaping linear `#card1Linear` heap cells (`BeyondPerceusSound.lean`). |
| **SESE Bump-Arena Mark-Reset Frames** | `zed/selfhost/stage1_driver/ir_opt_bump_arena.zed`, `ir_opt_tier23_driver.zed` | Non-escaping temporary subgraphs (such as intermediate ASTs) allocate via `s1_tier3_arena_alloc` and reclaim in $O(1)$ via `s1_tier3_arena_rewind` (`IR_BUMP_ARENA_RESET`) with zero per-node RC drops. |
| **Low-ZIR Final RC Peephole, Loop Hoist, & Slab Fastpath (Waves L1–L3)** | `low_zir_peephole_cfg_rc.zed`, `zed/selfhost/opt/lowzir_peep/{rc_loop_hoist,slab_bump_fastpath,fat_slice_sroa,tagged_union_niche}.zed` | Cancels adjacent `s1_rc_dup(x); s1_rc_drop(x)` pairs, elides immortal-const RC calls, hoists loop-invariant RC checks, and lowers hot slab bump allocations directly in Low-ZIR (`@cryptosafe`-safe, gated by `ir_validate`). |

### 3.2 Tier 1 / Tier 2 / Tier 3 Placement & Single-RC Collection Ownership

Every SSA value descends the UMP cost hierarchy (`zed/selfhost/zir/memory_plan.zed`, `zed/selfhost/stage1_driver/ir_opt_tier23_driver.zed`):

- **Tier 0 (Elided / Fused Stream):** Materialization eliminated completely by producer/consumer fusion (`0 B` heap, `0 B` stack, `0` RC ops).
- **Tier 1 (Scalarized Registers):** SROA and niche unboxing keep aggregates and tagged unions in SSA registers (`0 B` heap, `0` RC ops).
- **Tier 2 (Frame-Local Stack & Single-RC Collection Borrowing):**
  - Header-free stack promotion for non-escaping fixed arrays and scalar structs (`ir_opt_stack_local_arr.zed`).
  - **Single-RC Collection Element Borrowing:** An element's presence inside a live, unmutated collection *already* counts as its reference. Rather than bumping `rc` on every read and decrementing it immediately after:
    - `zed/selfhost/stage1_driver/ir_opt_arr_borrow_read.zed` rewrites `s1_arr_get_unchecked` / `s1_arr_get_checked` + paired `s1_rc_drop` into zero-RC **`s1_arr_get_unchecked_borrowed`** / **`s1_arr_get_checked_borrowed`** (`zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed`).
    - `zed/selfhost/stage1_driver/ir_opt_map_borrow_read.zed` rewrites `s1_map_get` / `s1_map_index_get` + paired `s1_rc_drop` / `s1_int_drop` into zero-RC **`s1_map_get_borrowed`** / **`s1_map_index_get_borrowed`** (`zed/prelude/rt_exports_s1_gap/s1_gap_map_borrow.zed`).
- **Tier 3 (Caller-Owned `sret` & Frame Bump-Arena):** `5..=16`-word return values (`s1_tier3_sret_slot`) and frame-scoped arenas (`s1_tier3_arena_mark` / `alloc` / `rewind`) avoid heap RC traffic altogether while enforcing strict pointer-kind separation (never emitting `s1_rc_dup`/`s1_rc_drop` on header-free pointers).

**When Single-RC Nested Borrowing Is Sound:** Because Zed has no interior mutability, single-RC element borrowing composes transitively across arbitrarily nested structures—such as `[Map(Utf8String, [T])]` (an array of multimaps containing arrays). A chain of borrowed lookups (`grid[i]` -> `m[key]` -> `bucket[j]`) performs **zero per-element `dup`/`drop` churn** iff three fail-closed invariants hold (checked by `ir_opt_arr_borrow_read.zed`, `ir_opt_map_borrow_read.zed`, and `ir_verify_no_interior_uaf` in `verify/lean/BorrowedInteriorPtrRcSound.lean`):

1. Every owning ancestor collection stays live and unmutated across the entire dominated read lifetime of the borrowed interior reference.
2. The borrowed element never escapes (only read-only field loads, comparisons, and verified read-only runtime calls).
3. Every control-flow exit path has an exact balanced drop before rewrite, and `@cryptosafe` functions are skipped verbatim.

### 3.3 CoW (`RC == 1`) In-Place Mutation, Auto-Swapout (`cs[c]*.method(...)`), & `@inPlace` (FIP)

Because Zed values are logically immutable, mutating a collection or struct uses copy-on-write (CoW): if `rc == 1`, mutate in place; if `rc > 1`, clone once and mutate the unique copy. Zed amplifies `RC == 1` in-place mutation through four mechanisms:

1. **Static `UNIQ=1` CoW Elision & Preheader Hoisting (`ir_opt_arr_uniq.zed`, `ssa_ump_elide.zed`):** When the ownership lattice certifies `Card == 1` (`Unique`), the compiler deletes the runtime `rc == 1` check and cold clone block altogether, and hoists `rc == 1`, `len`, and `data_p` out of counted loops.
2. **Outcome-Conditioned Argument Restitution (`zed/selfhost/zir/rc/outcome_disjoint.zed`):** Fallible updates like `xs.set(i, v) else #outOfBounds -> xs` pass `xs` at `rc == 1` with zero speculative `#dup`; on `#outOfBounds`, `#restitute` hands ownership back intact.
3. **Nested Auto-Swapout (`cs[c]*.method(...)` — `zed/selfhost/check/swapout/auto_swapout_plan.zed`, `zed/prelude/rt_exports_s1_ecs/s1_ecs_v091_cabi_p34.zed`):** Naively reading an inner container out of an outer container (`inner = cs[c]; inner = inner.push(v); cs = cs.set(c, inner)`) bumps `inner.rc` to `2` (one ref in `cs[c]`, one in `inner`), forcing a spurious deep copy! Writing **`cs[c]*.push(v)`** lowers to linear slot swap-out (`s1_arr_take_slot` -> mutate at `rc == 1` -> `s1_arr_put_slot`, with `s1_arr_restore_slot` on fallible error):

<pre><code>append_slot(cs: [[<b>f64</b>]], c: <b>int</b>, v: <b>f64</b>) -&gt; [[<b>f64</b>]] = <b>loop</b> i {
    <b>initial</b> .grid = cs;
    <b>while</b> i &lt; 1;
    <b>if</b> c &gt;= 0 &amp;&amp; c &lt; .grid.len {
        <i>// Lowers via s1_arr_take_slot / s1_arr_put_slot: inner [f64] stays at RC == 1!</i>
        .grid[c]*.push(v);
    }
}.grid;</code></pre>

4. **Opt-In `@inPlace` (FIP) Verification (`zed/selfhost/check/fip_inplace_contract.zed`, `zed/selfhost/stage1_driver/ir_opt_inplace_contract.zed`, `ir_opt_fip_reuse.zed`):** Annotating a performance-critical function with `@inPlace` turns FBIP in-place reuse into a **hard compile-time contract**. The verifier statically proves every update operates on `Card == 1` and every allocation pairs with a dominated `ReusePair`, rejecting accidental aliasing with an exact `InPlaceWitness` (`#escapedToReturn`, `#capturedInClosure`, `#aliasedByConsumer`, `#storedInSharedContainer`, `#parBranchShared`). Unannotated functions never fail compilation and fall back cleanly to CoW.

### 3.4 Unboxed Packed Arrays (Primitives + Hurwitz Algebras) & `@dense` Bit-Packing

Heap headers and RC operations disappear completely for numeric, geometric, and bit-level data (`design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md`, `zed/prelude/rt_core/rt_packed_dense.zed`):

- **Option A Packed Primitives (`elem_rc = 0`):** Sub-byte primitives (`[bool]`, `[f4]`/`[fp4]`/`[nf4]`, `[u1..u7]`, `[i1..i7]`, `[int[0..=255]]`) default to 1-byte flat storage; wider primitives pack at exact `1`/`2`/`4`/`8`/`16 B` widths. Packed 4-byte `[f32]` (`S1_ARR_AUX_PACKED_F32`) lowers to native single-precision scalar and SIMD auto-vectorization across ARM64 NEON `f32x4`, x86-64 AVX2 `f32x8`, RISC-V 64 RVV `e32`, and WebAssembly SIMD128 `f32x4`.
- **Contiguous Hurwitz Algebras (`elem_rc = 0`):** All three normed division algebras pack inline with zero boxing: `[complex(T)]` (`2x`), `[quat(T)]` (`4x`), and `[oct(T)]` (`8x` — `[oct(f64)]` is an exact 64-byte cache line).
- **`@unboxed` Flat Value Structs (`S1_ARR_AUX_UNBOXED`, `elem_rc = 0`):** Marking `@unboxed struct Vec3 { x: f32, y: f32, z: f32 }` packs `[Vec3]` as contiguous inline Array-of-Structs (AoS) memory with zero per-element heap allocations or RC headers.
- **Word-Granularity `@dense [T]` Bit-Packing (`S1_ARR_AUX_DENSE`, `1 <= W <= 63`):** Opt-in `@dense [bool]`, `@dense [f4]`, or `@dense [int[0..=7]]` packs elements LSB-first over owned native machine words (`64`-bit on 64-bit CPUs/Wasm, `32`-bit on 32-bit MCUs/GPUs):
  - **Zero-OOB Guard Word:** For any non-divisor straddling width (`W` not dividing `word_bits`), the backing allocation includes a **`+1` zero guard word** (`alloc_words = data_words + 1`), formally proving that branchless 2-word aligned loads (and single unaligned 64-bit loads for `W <= 57`) **never** read past owned memory (`design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md` §2.2, Theorems 1 & 2).
  - **Canonical Tail-Zero Invariant:** Every padding bit at `b >= len * W` and in the guard word is strictly `0`, unlocking mask-free word-wide `==`, hashing, bitwise operations, and hardware `popcount`.

### 3.5 Cross-Dylib Perceus Preservation (`ZABI v1`) & Zero-Copy `@borrowed` C-FFI

- **`ZABI v1` Shared `ZedRtContextV1` (`zed/backend/zabi_v1/zabi_v1_plugin_abi.zed`, `zed/lib/dynlib_v2/zabi_w101_perceus_boundary.zed`):** Unlike languages that drop down to a manual C ABI across shared-library boundaries, Zed's `ZABI v1` dynamic libraries (including `zedc-cross`'s `libzed_be_*` / `libzed_os_*` plugins and user `DynLib` modules) bind the host's `ZedRtContextV1` allocator and RC state on init. Ownership modes (`#ownOwned`, `#ownBorrowed`, `#ownFip` in `zed/lib/dynlib/zabi_type_hash_canon.zed`), immortal `.rodata` constants (`PERCEUS_RC_IMMORTAL = -1`), and `RC == 1` reuse tokens (`OP_REUSE_ACQUIRE` / `OP_REUSE_XFER` / `OP_REUSE_CONSUME`) are preserved intact across dylib boundaries with fail-closed conservation checks.
- **Zero-Copy `@borrowed` C-FFI & `BorrowedSlice` (`zed/selfhost/check/borrowed_ffi/borrowed_slice_ffi.zed`, `zed/selfhost/check/pillars/borrowed_dense_ffi.zed`, `zed/prelude/rt_core/rt_ecs_packed_store.zed`):** When interoperating with C via `@foreign("c", ...)`, marking read-only buffer parameters `@borrowed` passes `Bytes`, `Utf8String`, Option A packed primitives, Hurwitz arrays, and `@unboxed [T]` as direct read-only **`(const T *ptr, size_t len)`** C slices (`S1BorrowedSlice` / `BorrowedSlice`) with **zero copies and exact Perceus RC invariance** (`rc_after == rc_before`). Opt-in `@dense [T]` borrows strictly as raw bytes `(const uint8_t *ptr, size_t byte_len)` (`logical_bytes`, excluding private word padding and the guard word); attempting a typed element-pointer borrow on `@dense [T]` fails closed at compile time with `E_DENSE_ELEM_PTR_BORROW`.

<pre><code><b><i>@unboxed</i></b>
<b>struct</b> Vec3 { x: <b>f32</b>, y: <b>f32</b>, z: <b>f32</b> }

<b><i>@foreign</i></b>("c", "vec3_dot_sum")
vec3_dot_sum: (<b><i>@borrowed</i></b> a: [Vec3], <b><i>@borrowed</i></b> b: [Vec3]) -&gt; <b>f32</b> <b>with</b> <b>commutes</b>(<b>#all</b>);

<b><i>@foreign</i></b>("c", "fp4_dot")
fp4_dot: (<b><i>@borrowed</i></b> w: <b><i>@dense</i></b> [<b>f4</b>], n: <b>u64</b>, <b><i>@borrowed</i></b> x: [<b>f32</b>]) -&gt; <b>f32</b> <b>with</b> <b>commutes</b>(<b>#all</b>);</code></pre>

---

## 4. Producer/Consumer Fusion (Deforestation)

The fastest allocation is the one that never happens. Because Zed guarantees **zero value aliasing**, a non-escaping intermediate collection produced by stage $A$ and consumed exclusively by stage $B$ has no external observers during $A$'s execution. Zed's fusion passes (`zed/selfhost/stage1_driver/ir_opt_stream_fuse.zed`, `ir_opt_v7_deforest.zed`, `ir_opt_v11_loop_fusion_scev.zed`, and `zed/selfhost/opt/{cross_fn_fuse,carrier_fuse,codec_fuse,sm_fuse,online_reduce_fuse}/`) deforest entire multi-stage producer/consumer chains—iterating up to a fixed point (`SF_K[#max_rounds] = 4` in `ir_opt_stream_fuse.zed`)—into **single-pass, register-only accumulator loops** (`Tier 0` in the UMP).

### Concrete Zed Pipeline Examples

Idiomatic Zed uses `for` comprehensions, `.where(...)` / `.whereMap(...)` (Zed's filtering combinators—`.filter(` is rejected in favor of `.where`), `.map(...)`, `.foldl(...)`, and deterministic parallel reductions `><`:

<pre><code><i>/// Multi-stage array pipeline: generate -&gt; filter (.where) -&gt; transform (.map) -&gt; fold (.foldl).</i>
<i>/// Other languages heap-allocate intermediate arrays for `nums`, `evens`, and `squares`.</i>
<i>/// Zed's UMP + `ir_opt_stream_fuse` fuses all stages into a single zero-allocation register loop.</i>
sum_even_squares(n: <b>int</b>[0..=100000]) -&gt; <b>int</b> {
    nums = <b>for</b> i <b>in</b> 0..&lt;n { i + 1 };
    evens = nums.where(x -&gt; x <b>mod</b> 2 == 0).orderedValues;
    evens.map(x -&gt; x * x).orderedValues.foldl(0, (acc, v) -&gt; acc + v)
}

<i>/// Deterministic balanced-tree reduction (`&gt;&lt;`) with zero intermediate materialization:</i>
sum_scaled(xs: [<b>f64</b>], scale: <b>f64</b>) -&gt; <b>f64</b> =
    xs.map(x -&gt; x * scale).orderedValues &gt;&lt; (+) <b>else</b> <b>#empty</b> -&gt; <b><i>@sentinel</i></b> 0.0;</code></pre>

Zed generalizes deforestation far beyond simple arrays via **Laws `M1`–`M6`** (`design/05-compilation-and-runtime/10-unified-memory-plan.md`, `docs/ZERO_ALIAS_BEYOND_PERCEUS_SPEC.md` §5):

- **`M1` / `M2a` / `M2b` / `M2c` (Algebraic Map Deforestation):** Eliminates intermediate `Map(K, V)` allocations entirely for injective key producers (`M1`), bounded point-query lookups (`M2a`), homomorphic aggregations (`M2b`), and map-to-map chains (`M2c`).
- **`M3` (Idempotent Set Elision):** Eliminates intermediate `Set(T)` allocations when the consumer folds with a commutative, associative, idempotent operator (`max`, `min`, `||`, `&&`, `.contains`).
- **`M4` / `M5` / `M6` (State-Machine & $k$-Stage Codec Fusion):** Co-specializes push/consume pipelines (`Stage_1 (Bytes) |> Stage_2 (UTF-8) |> ... |> Stage_k (Parser) |> Sink`) into one flat `Theta` loop with `UMP-3A` SROA on emitted tokens—`0 B` intermediate heap allocation and immediate failure-atom short-circuiting.

```mermaid
flowchart TD
    subgraph Unfused["Naive Execution (Other Languages: 3 Heap Allocations)"]
        U1["Stage 1: for i in 0..n (Heap Alloc Array 1)"] --> U2["Stage 2: .where(even) (Heap Alloc Array 2)"]
        U2 --> U3["Stage 3: .map(x * x) (Heap Alloc Array 3)"]
        U3 --> U4["Stage 4: .foldl(0, +) / >< (+) (Read & Free 3 Arrays)"]
    end

    subgraph Fused["Zed UMP + ir_opt_stream_fuse / ir_opt_v7_deforest (0 Heap Allocations)"]
        F1["Init: i = 0, acc = 0 (CPU Registers)"] --> F2{"i < n ?"}
        F2 -- "Yes" --> F3["x = i + 1; check (x mod 2 == 0)"]
        F3 -- "Match" --> F4["acc = acc + (x * x); i = i + 1"]
        F3 -- "Skip" --> F5["i = i + 1"]
        F4 --> F2
        F5 --> F2
        F2 -- "No" --> F6["Return acc (0 B Heap, 0 RC Ops)"]
    end

    Unfused -. "Compile-Time Algebraic Deforestation" .-> Fused
```

---

## 5. Stack Management & Virtual-Thread Stack Preservation

Heap elimination and exact Perceus reclamation solve heap overhead, but deep recursion and high-fanout concurrency also demand principled **call-stack management**. Zed uses a **three-tier stack architecture** whose policy dispatch is **partially evaluated and tree-shaken at compile time**—guaranteeing zero overhead on platforms with 64-bit virtual memory while supporting unbounded dynamic stacks and carrier-detached virtual threads everywhere.

### 5.1 Compile-Time Policy Selection & Zero-Overhead Tree-Shaking

Zed never branches at runtime between lazy virtual stacks and dynamically copied stacks. The target profile selects the active stack policy as a compile-time constant, and partial evaluation plus dead-code elimination tree-shake out every unused mechanism:

- On 64-bit OS targets supporting lazy virtual stacks, **zero** prologue stack-limit checks, **zero** stack-copy/shrink helpers, and **zero** stack-map metadata tables are emitted into synchronous native code (`0.0%` per-call overhead, audited via `objdump`/`nm`).
- Only platforms without large virtual address overcommit (`wasm32`, 32-bit/no-MMU targets) and call graphs that explicitly suspend arbitrary-depth virtual threads emit the contiguous copying-stack machinery.

```mermaid
flowchart TD
    A["Function Call / Task Execution"] --> B{"Tail Call?"}
    B -- "Yes (All Targets)" --> C["Tier 1: Guaranteed TCO<br/>Lowered to loop / jmp (O(1) stack, Perceus drops before transfer)"]
    B -- "No (Compile-Time PE Dispatch)" --> D{"64-Bit Lazy VA Target?<br/>(Linux / macOS / Windows x64, ARM64, RV64)"}
    D -- "Yes (Native / Carrier Execution)" --> E["Tier 2: Lazy Virtual Stack<br/>MAP_NORESERVE / MEM_RESERVE (0.0% per-call hit)<br/>4 KiB demand paging + MADV_DONTNEED tail reclaim<br/>PROT_NONE guard page + sigaltstack -> exit 3"]
    D -- "No (wasm32, 32-bit / No-MMU)<br/>or Parked Arbitrary-Depth Virtual Thread" --> F["Tier 3: Contiguous Copying Stack<br/>Zero user &local ptrs -> compact compiler stack maps<br/>2x grow on overflow; 1/2x shrink when live <= 1/8 cap<br/>System-stack switch across @foreign C FFI"]
```

### 5.2 Guaranteed Tail-Call Optimization (All Platforms)

On every target backend (`x86_64`, `aarch64`, `riscv64`, `wasm32`/`wasm64`), Zed guarantees **Tail-Call Optimization (TCO)** for both self-recursive and mutually recursive tail calls. Perceus sequences all dead-value `#drop` and `#tryReuse` operations strictly *before* the tail transfer, allowing tail calls to lower directly to in-place register moves and jumps (`jmp` / `b`) with strictly $O(1)$ stack space and zero frame allocation.

### 5.3 Lazy 64-Bit Virtual Stack Reservations (`0.0%` Per-Call Overhead)

On 64-bit operating systems with demand-paged virtual memory (Linux, macOS, and Windows across `x86_64`, `aarch64`, and `riscv64`), Zed reserves large configurable virtual stacks (`ZED_STACK_SIZE`, defaulting to `128–256 MiB`) for main and OS carrier threads using native OS virtual memory primitives:

- **Zero Upfront Physical Commit:** Linux and macOS reserve stacks via `mmap(MAP_ANONYMOUS | MAP_PRIVATE | MAP_NORESERVE)` (and Mach-O `-stack_size`); Windows uses `MEM_RESERVE` with a sliding `PAGE_GUARD` page (`/STACK`). Physical RAM is committed strictly 4 KiB at a time on first page touch, so programs with modest call depths consume zero additional resident RAM while supporting 16×–32× deeper non-tail recursion than standard 8 MiB OS stacks without requiring users to raise `ulimit -s`.
- **Mandatory Guard-Page Probing:** Any frame of at least one page (`>= 4 KiB`) emits deterministic per-page stack probing (`__chkstk` on Windows, inline probe loops on Linux/macOS/ARM64/RV64) so a large frame can never skip past the guard page into adjacent mappings.
- **Tail-Page RSS Reclamation:** Once deep recursion unwinds back toward normal stack depth, the runtime releases touched deep tail pages back to the OS (`madvise(MADV_DONTNEED)` on Linux/macOS, `VirtualAlloc(MEM_RESET)` on Windows) so transient recursion spikes do not permanently inflate resident memory.
- **Fail-Closed Guard Page & Alternate Signal Stack (`exit 3`):** Every virtual stack ends at a `PROT_NONE` (or `PAGE_GUARD`) overflow guard page paired with a dedicated 64 KiB static `.bss` alternate signal stack (`sigaltstack` + `SA_SIGINFO | SA_ONSTACK`, zero heap allocations in `zed/prelude/rt_exports_s1_abi/s1_abi_stack_guard.zed`). Hitting the guard page prints `error: stack overflow` to `stderr` and exits cleanly with status **`3`** (never silently OOM-freezing the host or crashing with a bare `SIGSEGV`), while unrelated memory faults restore `SIG_DFL` and re-deliver normally (`exit 139`).

### 5.4 Dynamic Contiguous Copying Stacks & Virtual-Thread Parking

Two scenarios cannot rely on a large fixed virtual stack per task:

1. **Platforms without 64-bit lazy VA overcommit** (such as `wasm32` linear memory and 32-bit or no-MMU embedded targets).
2. **Suspended virtual threads detached from carrier threads:** When a virtual thread parks on a blocking barrier, semaphore, channel, or I/O operation so its OS carrier thread can immediately execute other ready work, its live execution state must be preserved across carrier remappings without pinning a `128–256 MiB` VMA (and guard-page VMA count against Linux's `vm.max_map_count`) per parked virtual thread.

Zed handles both cleanly without sacrificing safety or C FFI interoperability:

- **Stackless Perceus Continuation Frames at Known Suspend Points:** Whenever a virtual task's suspension points are statically bounded, the compiler lowers its live state across barriers/awaits into a compact, Perceus-managed continuation struct on the heap—pinning zero OS stack bytes while parked and freeing immediately upon resumption.
- **Go-Style Contiguous Copying Stacks (Fallback & Arbitrary-Depth Parked Virtual Threads):** Because safe Zed forbids user-accessible `&local` interior pointers into the call stack, the compiler has complete knowledge of every pointer referencing a stack frame (saved frame pointers `rbp`/`x29`, hidden caller-owned `sret` pointers, and internal spill slots) and records them in compact per-call-site stack maps:
  - **Exponential `2×` Growth:** When a copying stack runs out of space, the runtime allocates a contiguous buffer of **`2×`** capacity, copies the live frames, and adjusts the compiler-tracked frame pointers cleanly—avoiding the hot-split thrashing cliffs of segmented/split stacks.
  - **Hysteresis Stack Reclamation (`<= 1/8` -> `½×`):** Whenever a copying stack's live usage falls to **`<= 1/8` of its allocated capacity** at a safe-point or virtual-thread park boundary (floored at the minimum initial stack size), the runtime reallocates and **halves (`½×`)** the stack buffer. A single transient deep recursion therefore never pins large stack memory for the lifetime of the program, while the `1/8` threshold provides ample hysteresis to prevent grow/shrink ping-pong thrashing.
  - **Foreign C FFI System-Stack Switch:** Calls across `@foreign` boundaries execute on the carrier thread's native OS system stack so foreign C frames never observe stack relocation and always receive full native ABI stack headroom.

---

## 6. Verification & Instrumentation

Zed pairs its static proofs with deterministic runtime accounting and zero-overhead native instrumentation:

1. **Exact Live-Object Accounting (`ZED_S1_VERIFY_LIVE_ZERO=1`):**
   - Every mortal slab or page-pool allocation increments `g_s1_live_objects` at `__rt_state_base()` (`s1_heap_live_objects()` / `s1_rc_live_objects()` in `zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed`), and every reclaim decrements it.
   - Running any compiled Zed binary with `ZED_S1_VERIFY_LIVE_ZERO=1` executes `s1_verify_live_zero()` at process exit, draining internal runtime caches (`slab_inv_cache_release_all`, `slab_nf_release_all`, `slab_cc_release_all`, `slab_pool_drain`) and asserting `g_s1_live_objects == 0` (failing closed with a non-zero exit if even a single object leaked).
2. **Strict Runtime Integrity Auditing (`ZED_RT_STRICT=1` & `ZED_RT_ASSERT_UNIQUE=1`):**
   - `ZED_RT_STRICT=1` enables `s1_strict_audit_ptr` (`zed/prelude/rt_core/rt_perceus_slab34.zed`, `design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md` §2.3), trapping corrupt `Z13_HDR_MAGIC`, invalid handles, shared writes, use-after-free, double-free, and overlapping `S1Arr` layout flags.
   - `ZED_RT_ASSERT_UNIQUE=1` (`emit_ump_assert_unique_if_poison` in `zed/selfhost/codegen/ssa_ump_elide.zed`) dynamically asserts that every statically certified `Unique` (`Card == 1`) header genuinely holds `rc == 1` at runtime.
3. **Opt-In `--valgrind-slab` Memcheck, Callgrind / Massif, & DWARF-5 Debug Info (`-g` / `--debug-mode`):**
   - Default release builds (`s1_abi_slab_hooks.zed`, `SLAB_HOOKS_ENABLED = 0`) emit **zero** Valgrind symbols, magic-NOP bytes, or redzone overhead (`0%` default overhead).
   - Opt-in `--valgrind-slab` (`bash scripts/lib_zed_repo_gate.sh run rt-link-helper -- --valgrind-slab`) builds `libzed_rt_pure_valgrind.a` using `s1_vg_slab_enabled.zed` + pure-Zed ELF64 client-request emitter `s1_vg_client_req_elf.zed` (`z20a_vg_client_req.o`), wrapping slab allocations in 16-byte leading/trailing `NOACCESS` redzones and emitting Memcheck client requests catching leaks, UAF, redzone OOB writes, and uninitialized recycled-slot reads.
   - Compiling with `-g` / `--debug-mode` emits DWARF-5 line tables and `.eh_frame` unwind info (`zed/backend/x64_full/tests/perf_dwarf5_perf_valgrind_line_info_rtg_tests.zed`, `zed/tests/v091_fuzz_suites/w195_35_dwarf_debuginfo_rtg_tests.zed`), enabling exact line-level auditing under **Valgrind Memcheck** (`0` errors, `0` bytes leaked—enforced across pure-Zed Valgrind E2E and stress gates via `bash scripts/lib_zed_repo_gate.sh run valgrind-gate`) as well as Callgrind and Massif profiling (`scripts/profile_selfhost_compile.sh --valgrind`).
4. **Deterministic Chaos & Zero-Trust Formal Proofs:**
   - `zedc sim` runs VOPR deterministic fault-injection campaigns asserting `live_objects == 0 && open_resources == 0` with 1-minimal trace shrinking.
   - Core Beyond-Perceus soundness theorems (including negative-control counterexamples) are machine-checked in Lean 4 under `lean --trust=0 -DwarningAsError=true` (`verify/lean/PerceusNoAliasStaticReuseSound.lean`, `BeyondPerceusSound.lean`, `BorrowedInteriorPtrRcSound.lean`, `DominatedBorrowSliceSound.lean`, `InPlaceContractFipSound.lean`, `Ump8CarrierCodecFuse.lean`).

```bash
# Run a compiled pure-Zed binary with exact zero-leak and strict header auditing:
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./my_app

# Audit with Valgrind Memcheck (with DWARF-5 line info via -g):
zedc build -g my_app.zed -o my_app
valgrind --leak-check=full --error-exitcode=99 ./my_app
```

---

## 7. Comparative Summary

| Dimension | Zed (Extended Perceus + UMP) | Rust (Borrow Checker) | Go / Java / JS (Tracing GC) | C / C++ (Manual / RAII) | Swift / Python (Standard RC) |
| --- | --- | --- | --- | --- | --- |
| **Memory Safety** | Guaranteed spatial + temporal safety; zero cycles by construction (`HeapDAG`) | Guaranteed in safe Rust; `unsafe` escape hatch | Guaranteed spatial + temporal safety | Unchecked (`malloc`/`free`, UAF, double-free, OOB) | Safe, but requires `weak`/`unowned` or cycle GC |
| **Deallocation Timing** | **Exact last use** (mid-expression / branch entry; immediate `#tryReuse`) | Lexical scope exit (`Drop` at `}` unless moved) | Nondeterministic (deferred to GC cycle) | Manual `free()` or lexical scope exit (C++ RAII) | Lexical scope exit / end of statement (plus cycle GC in Python) |
| **GC Pause Times** | **None** (`0 ms`) | **None** (`0 ms`) | Stop-the-world / concurrent tracing pauses & write barriers | **None** (`0 ms`) | None (Swift) or cycle-collector pauses (Python) |
| **Lifetime / Ownership Friction** | **None** (value semantics; opt-in `@inPlace` only where desired) | Lifetime annotations (`'a`), borrow-checker & interior mutability (`RefCell`) | **None** | Manual ownership discipline | Weak-reference dance to break retain cycles |
| **Allocator & Runtime** | Pure-Zed slab (`16..1024 B`) + power-of-2 page pool over raw `mmap`/`munmap`; **zero `libc`** | System `malloc`/`free` (or custom global allocator) | Managed GC heap & runtime | `libc` `malloc`/`free` / `new`/`delete` | System `malloc`/`free` / pymalloc |
| **RC / Boxing Overhead** | Compiled away via UMP (Tier 0–3 fusion, SROA, borrowed params/ADT/collections, packed/Hurwitz/`@dense`) | Zero RC (unless `Rc`/`Arc` used explicitly) | Per-object GC headers & tracing overhead | Zero RC (unless `std::shared_ptr`) | Frequent `retain`/`release` traffic (often atomic) |
| **Stack Management & Recursion** | Compile-time PE 3-tier: guaranteed TCO (all targets) + 64-bit lazy virtual stacks (`0.0%` hit, `MADV_DONTNEED`, `sigaltstack` -> `exit 3`) + `2×`/`½×` (`<= 1/8`) copying fallback & compact parked virtual threads | Fixed OS stacks (2–8 MiB), no guaranteed TCO; opt-in `stacker` crate | Contiguous copying stacks (Go, ~1–3% prologue check) or fixed/GC stacks (Java/JS) | Fixed OS stacks (typically 1–8 MiB), raw `SIGSEGV` on overflow | Fixed OS stacks (Swift) or heap interpreter frames with fixed recursion limit (Python) |
| **In-Place Functional Mutation** | Automatic CoW (`RC == 1`), `#tryReuse`, `cs[c]*.method(...)` swap-out, opt-in `@inPlace` | Explicit `&mut` in-place mutation | Allocates new values or mutates aliased references | Explicit pointer mutation | CoW on stdlib collections (Swift); mutable objects (Python) |
| **Cross-Dylib Ownership** | Native **`ZABI v1`** (`ZedRtContextV1` preserves owned/borrowed/reuse) + `@borrowed` C-FFI | Unstable Rust ABI; falls back to C ABI (`extern "C"`) | C ABI / JNI / cgo marshaling | C ABI / platform C++ ABI | Swift ABI (Apple) / CPython C-API refcount discipline |

---

## Further Reading

- [`ZERO_ALIAS_BEYOND_PERCEUS_SPEC.md`](../ZERO_ALIAS_BEYOND_PERCEUS_SPEC.md) — Normative specification of Passes #1–#8, UMP cost tiers, and Lean 4 soundness proofs.
- [`ZED_STYLE_GUIDE.md`](../ZED_STYLE_GUIDE.md) — Idiomatic `.where`, `><`, `cs[c]*.method(...)`, `@unboxed`, `@dense`, and `@borrowed` patterns.
- [`design/05-compilation-and-runtime/01-zir-and-memory.md`](../../design/05-compilation-and-runtime/01-zir-and-memory.md) — ZIR RVSDG architecture, Construction-Rank Acyclicity, and Perceus lowering.
- [`design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md`](../../design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md) — Word-granularity `@dense [T]` ABI, guard-word proofs, and per-ISA lowering.
- [`design/05-compilation-and-runtime/10-unified-memory-plan.md`](../../design/05-compilation-and-runtime/10-unified-memory-plan.md) — Algebraic allocation elision (Laws `M1`–`M6`) and static Perceus partial evaluation.
- [ZedPL Official Site](https://zedpl.org/) | [`ZedPL/zedc` Wiki](https://github.com/ZedPL/zedc/wiki)
