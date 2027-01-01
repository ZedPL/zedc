# Post-Release Roadmap: Compiler-Chosen Physical Memory Layouts & Prelude Un-Hardwiring

**Status:** Scheduled immediately after the upcoming release
**Scope:** Principled, formally verified, benchmark-driven compiler selection of physical memory layouts across arrays, tensors, multi-level maps/remaps, structs, and recurrence/DP wavefront tables — plus migrating hard-wired prelude implementations into compiler-reasoned Zed prelude code over minimal intrinsics.

---

## 1. Core Principle: Logical Semantics vs. Compiler-Chosen Physical Storage

In Zed, pure values have **zero aliasing**, **no pointer arithmetic**, and **no observable raw memory layout** outside explicit ABI boundaries (`@repr(C)`, `@packed`, `struct ... grammar`, FFI, and `@cryptosafe` timing boundaries). Just as multi-level keyspace remapping (`design/03-core-calculus-and-semantics/03-collections-and-remapping.md`) lets programmers freely change the logical nesting of keys without dictating physical storage, the compiler is free to choose the **physical memory layout** of any closed-lifetime or whole-program-specialized allocation to maximize:

1. **Spatial cache coherency** (unit-stride L1/L2 prefetching, eliminating power-of-2 cache-set conflict misses, hot/cold cache-line separation).
2. **SIMD vectorization efficiency** (contiguous AVX2/NEON/RVV loads/stores without gather/scatter or shuffle overhead).
3. **Peak RSS & allocator footprint** (bounded-lookback rolling ring buffers for DP tables, single-RC SoA backing buffers, dense bit-packed element carriers).
4. **Parallel wavefront scalability** (disjoint cache-line ownership per worker thread with zero false sharing).

Every physical layout transform MUST be **100% semantically invisible**, **fail-closed behind a tiny-TCB certificate checker**, **mechanized in zero-trust Lean 4** (with negative-control counterexamples), **Valgrind `0/0` clean**, and **validated with before/after unloaded hardware-PMU benchmarks** (cycles, retired instructions, L1/LLC miss rate, peak RSS, and `1C -> 16C` scaling).

---

## 2. Comprehensive Audit of Physical Layout Optimization Opportunities in Zed

### 2.1 Multi-Dimensional Arrays & Tensors: Axis Permutation & Cache Blocking
- **Transforms:**
  - **Row-major <-> Column-major <-> General Axis Permutation $\pi \in S_d$:** Inspect inner-loop access strides across all dominated consumers; pick $\pi$ placing the innermost vectorizable loop index in the contiguous unit-stride dimension.
  - **Cache-Aware Tiling / Blocking ($B_1 \times \dots \times B_d$)** and **Morton / Z-Order Layout** for 2D/3D stencils, GEMM, and spatial grids where both axes are traversed across phases or power-of-2 strides trigger L1 set-associativity thrashing.
  - **Multi-Level Remap Fusion:** When a logical `remap` permutes key levels, either zero-copy view over an already-aligned physical axis order or fuse the physical layout choice into the producer so the remap vanishes completely.
- **Safety Invariant (`LayoutPermCert`):** $\pi$ is a verified bijection on the statically/dynamically bounded index domain; every live read/write within the allocation's escape-closed lifetime (or whole-program polyvariant clone) transforms through $\pi$; any boundary crossing to FFI/`@repr(C)`/`grammar`/external ABI either disables permutation or inserts a verified repack.

### 2.2 Array-of-Structs (`AoS`) <-> Struct-of-Arrays (`SoA`) <-> `AoSoA<W>`
- **Transforms:**
  - **Full `SoA`:** Transform `[S]` (or `Map(K, S)`) into a **single-RC container** holding contiguous per-field slabs `(len, cap, f0_ptr, f1_ptr, ...)` — zero per-element RC headers, single Perceus `rc`, unit-stride SIMD loads on hot fields, zero cold-field cache pollution.
  - **SIMD-Width `AoSoA<W>` (`W = 4` for AVX2 `i64`/`f64`, `W = 8` for `i32`/`f32`):** Interleave $W$-wide field vectors in blocks of $W$ elements so random element lookups hit 1–2 cache lines while inner loops execute pure unit-stride vector loads/stores.
  - **Planar vs. Interleaved Numeric Tuples:** Split `(re, im)` / `(x, y, z, w)` / quaternion / octonion arrays into planar lanes when FMA SIMD pipelines dominate, or keep interleaved when random element gathers dominate.
- **Profitability Cost Model:** Compute hot-field fraction $\rho = \text{bytes}(\text{accessed fields}) / \text{bytes}(S)$, SIMD loop trip count, and random-access ratio; choose `AoS`, `SoA`, or `AoSoA<W>` deterministically and fall back to `AoS` on escaping/ABI-constrained allocations.

### 2.3 Recurrence Relations -> DP Tables with Wavefront Propagation & Rolling Buffers
- Zed's indexed definitions (`dp[i in 0..<n, j in 0..<m] = ... with ...`) and bounded-lookback `loop` frames (`walk::frames[t - k]`) expose **exact algebraic dependence vectors** $\vec{d}_1, \dots, \vec{d}_m$ directly from the static checker (`check/gen/indexed_bounds_1d.zed`, `check/gen/loop_plan.zed`).
- **Transforms:**
  1. **Wavefront / Anti-Diagonal Physical Layout:** When parallelizing a 2D/kD DP recurrence along wavefront $w = \vec{\alpha} \cdot \vec{i}$ (e.g., edit distance, LCS, Smith-Waterman, 2D Gauss-Seidel/SOR, triangular DP), lay out the table physically by `(wavefront, intra_wave_idx)` so every parallel wavefront performs **contiguous, unit-stride, SIMD-vectorizable reads and writes** with zero cross-thread false sharing!
  2. **Bounded-Lookback Ring-Buffer Projection:** When the maximum dependence distance along the advancing wavefront/time axis is $K$ (e.g., $K = 1$ or $K = 2$) and only the final boundary/cell (or final slice) escapes, collapse the $O(N \cdot M)$ physical table into a $(K + 1)$-row rolling ring buffer ($O(K \cdot M)$ L1/L2-resident storage) with compile-time modulo/pointer-swap rotation!
  3. **Cache-Oblivious / Diamond Tiling** for multi-step stencils where repeated wavefront passes reuse spatial tiles in L1/L2 before advancing time.
- **Safety Invariant (`WavefrontLayoutCert`):** Verified positive wavefront schedule $\vec{\alpha} \cdot \vec{d}_r > 0$ for all dependence vectors $\vec{d}_r$, exact boundary initialization coverage, verified liveness window $\max_r (\vec{\alpha} \cdot \vec{d}_r) \le K$ before ring-buffer eviction, and zero escaping references to evicted generations.

### 2.4 Dense Bit-Packing, Multi-Level Maps & Hot/Cold Struct Splitting
- **Dense Bit-Packed Element Storage:** Automatically pack `[bool]` (1-bit), `[int[lo..=hi]]` (2/4/8/16/32-bit biased), and closed-enum arrays into word-packed lanes with SIMD bit-parallel bulk operations (generalizing `design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md`).
- **Multi-Level Map / BidiMap Physical Backing Selection:** Choose flat direct-index arrays for dense bounded integer keys (`int[0..N)`), CSR (Compressed Sparse Row) for read-mostly nested maps `Map(K1, Map(K2, V))`, and Swiss-table flat open addressing for dynamic sparse keys.
- **Hot/Cold Struct Field Reordering & Splitting:** Pack frequently co-accessed fields into the first 64-byte cache line and split rarely-read cold/diagnostic fields out of non-`@repr(C)` / non-`grammar` structs.
- **Contiguous Arena Preorder / BFS Flattening** for immutable trees/ASTs/graphs built in SESE bump arenas.

---

## 3. Principled Implementation & Verification Plan

1. **Phase 1 — Static Escape, Access-Pattern & Dependence Analysis (`zed/selfhost/opt/layout/`):**
   - Whole-program closed-lifetime & escape lattice (`ClosedLocal`, `PolyvariantSpecialized`, `AbiPinned`).
   - Loop-nest stride, field-subset, and DP dependence-vector extractor wired into ZIR + `stage1_driver`.
   - Deterministic cost model producing a `PhysicalLayoutPlan` per allocation site (with explicit opt-out for `@repr(C)`, `@packed`, `grammar`, FFI, and `@cryptosafe`).
2. **Phase 2 — Formal Proofs & Tiny-TCB Certificate Checkers (`verify/lean/` + `zed/selfhost/verify/`):**
   - Zero-trust Lean 4 proofs (`LayoutBijectionSound.lean`, `SoaTransformSound.lean`, `WavefrontRingBufferSound.lean`) with negative-control counterexamples.
   - Linear-time tiny-TCB certificate checker validating every rewritten load/store/alloc/drop/boundary against `PhysicalLayoutPlan`.
3. **Phase 3 — Lowering, Codegen & Runtime Integration:**
   - Single-RC SoA/AoSoA container lowering, permuted-axis index lowering, wavefront-major DP lowering + ring-buffer rotation, and AVX2/NEON/RVV unit-stride vectorization hooks.
4. **Phase 4 — Verification & Before/After Benchmark Report:**
   - Differential bit-identical parity tests (`ZED_LAYOUT_OPT=0` vs `ZED_LAYOUT_OPT=1`) across all tests + benchmarks.
   - Valgrind `0/0` + `ZED_S1_VERIFY_LIVE_ZERO=1` across all layout tiers.
   - Unloaded `1C -> 16C` hardware-PMU benchmark suite covering: GEMM/transpose, `nbody`/particle AoS->SoA, multi-level map remap/join, 2D edit-distance / Smith-Waterman / 2D stencil wavefront DP, bit-packed sieve/histogram, and compiler self-compile IR tables — reporting before/after wall time, retired instructions, L1/LLC cache misses, SIMD IPC, binary size, and peak RSS.

---

## 4. Also Scheduled Post-Release: Un-Hardwiring the Prelude

- Audit all hard-wired prelude types/methods (`Array`, `Map`, `Set`, `BidiMap`, `Utf8String`, `Bytes`, `Int`/`BigInt`, `Result`/failure helpers) and move every pure algorithm out of compiler-hardcoded lowering into ordinary `.zed` prelude source built over a minimal, verified compiler-intrinsic core (`alloc`, `load`, `store`, `rc`, `cas`, `simd`, `syscall`), enabling Perceus, overlays, physical layout specialization, SROA, and partial evaluation to reason about and optimize standard-library internals uniformly with user code.
