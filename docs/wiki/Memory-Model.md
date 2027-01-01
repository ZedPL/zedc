# Memory Model & Unified Memory Plan

> **Canonical Reference:** Synced with [`docs/MEMORY_MODEL.md`](https://github.com/ZedPL/zedc/blob/main/docs/MEMORY_MODEL.md) and [`design/05-compilation-and-runtime/10-unified-memory-plan.md`](https://github.com/ZedPL/zedc/blob/main/design/05-compilation-and-runtime/10-unified-memory-plan.md) in [`ZedPL/zedc`](https://github.com/ZedPL/zedc) · [zedpl.org](https://zedpl.org/) · [Wiki Home](Home)
> **Companion Wiki Guides:** [Home](Home) · [Partial Evaluation](Partial-Evaluation) · [Dynamic Libraries & `ZABI v1`](Dynamic-Libraries) · [Features](Features) · [Verification](Verification) · [Fuzzing & Concolic Testing](Fuzzing-and-Concolic-Testing) · [Bootstrapping](Bootstrapping)

**Garbage-free, deterministic memory and stack management without a borrow checker, tracing GC, or `libc` `malloc`/`free`.**

Most compilers treat **reference-counting overhead elimination**, **escape analysis / scalar replacement**, **stack management**, and **cross-function collection or codec deforestation** as unrelated subsystems. In **Zed**, all of them are unified under **one compile-time partial evaluation architecture** — the **Extended Perceus Memory Model & Unified Memory Plan (UMP)** — operating over Zed's acyclic RVSDG intermediate representation (`ZirModule`) and explicit data-dependency graph (DDG), enabled by **zero value aliasing** (no mutable references, no interior mutability, and strict construction-rank acyclicity).

---

## Executive Overview: Allocation as Residualized Demand

In a pure, acyclic-DAG language where values cannot be mutated through shared aliases, every runtime heap allocation and every runtime Perceus reference-count check exists for at most two structural reasons:

1. **Temporal Bridging:** A value produced at step $t_1$ is observed at step $t_2 > t_1$ in an order, multiplicity, or random-access pattern that cannot be co-scheduled directly in SSA registers.
2. **Unresolved Dynamic Sharing:** A materialized heap object may have more than one live consumer whose relative lifetimes or update order are not statically decided.

The Unified Memory Plan assigns every ZIR SSA value $v$ a certified triple:

```math
\text{MemoryPlan}(v) \;=\; \big(\text{Materialization}(v),\; \text{Ownership}(v),\; \text{Algebra}(v)\big)
```

and drives $v$ as far **downward** in runtime cost as Zed's isolated tiny-TCB verifier (`zed/selfhost/verify/`) can **independently certify in $O(V + E)$ linear time** (failing closed to standard dynamic Perceus on any unproven edge):

| Cost Tier | `Materialization(v)` | `Ownership(v)` | Runtime Heap & RC Cost |
| --- | --- | --- | --- |
| **Tier 0** | `Elided::FusedStream` | None (vanished) | `0 B` heap, `0 B` stack, `0` RC ops |
| **Tier 1** | `Elided::Scalarized` (SROA) | None (SSA registers) | `0 B` heap, `0 B` stack, `0` RC ops |
| **Tier 2** | `Placed::StackLocal` | `Unique` (frame-scoped) | `0 B` heap, `0` RC header word, `0` `free()` |
| **Tier 3** | `Placed::RegionArena` / `sret` | Region-scoped / caller-owned | Bump allocation, $O(1)$ bulk release, `0` RC |
| **Tier 4a** | `Placed::Heap` | `Borrowed` | Existing heap block, `0` `Dup`, `0` `Drop` |
| **Tier 4b** | `Placed::Heap` | `Unique` ($\text{rc} = 1$) | `0` `rc == 1` checks, `0` CoW fallback, direct `drop_unique` |
| **Tier 4c** | `Placed::Heap` | `KnownShared` ($\text{rc} \ge 2$) | Branchless `rc -= 1`, `0` free branch |
| **Tier 4d** | `Placed::Heap` | `Dynamic` ($\text{rc} \ge 1$) | Standard Perceus RC & CoW |

```mermaid
%%{init: {'flowchart': {'wrappingWidth': 420, 'padding': 16, 'nodeSpacing': 28, 'rankSpacing': 36}}}%%
flowchart TD
    SRC["`**Zed Source**
    Pure Values, Zero Aliasing`"] --> ZIR["`**ZIR RVSDG + EdgeFacts**
    Perceus ModuleRcPlan`"]
    ZIR --> P1["`**Axis I: Algebraic & Codec Fusion**
    Cross-Function Producer/Consumer Deforestation (Laws M1–M6)`"]
    P1 --> P2["`**Axis II: Placement Collapse**
    Inter-Procedural SROA, StackLocal & RegionArena Placement`"]
    P2 --> P3["`**Axis III: Ownership Specialization**
    StaticCard Lattice & Polyvariant RC Specialization`"]
    P3 --> CERT["`**Tiny-TCB Fail-Closed Verifiers**
    O(V+E) BLAKE3 Certificates, ir&#95;validate, mop&#95;verify`"]
    CERT --> CG["`**Pure-Zed Native / Wasm Codegen**
    Unconditional rc == 1 Shims & Zero-libc Slab Runtime`"]
```

---

## 1. Canonical Perceus Foundation & Memory Safety Without a Borrow Checker, GC, or `malloc`/`free`

### 1.1 Canonical Perceus Calculus

Zed's fail-closed floor is the **Perceus** exact reference-counting calculus introduced by Alex Reinking, Ningning Xie, Leonardo de Moura, and Daan Leijen:

- **Canonical Paper:** [*Perceus: Garbage Free Reference Counting with Reuse*](https://www.microsoft.com/en-us/research/wp-content/uploads/2020/11/perceus-tr-v1.pdf) (MSR-TR-2020-42; PLDI 2021, DOI `10.1145/3453483.3454032`).

Perceus is implemented in Zed's ZIR planner (`zed/selfhost/zir/rc_{model,liveness,insert,borrow,reuse,verify}.zed`) with six explicit RC operations (`RcOp` in `zed/selfhost/zir/rc_model.zed`):

| `RcOp` Variant | Role in Zed's Perceus Planner |
| --- | --- |
| `#dup(ValueId)` | Increments the reference count of a live heap or mixed value before a non-final use. |
| `#drop(ValueId)` | Decrements the reference count immediately at the exact last use; reclaims when `rc` reaches `0`. |
| `#tryReuse(ValueId, NodeId)` | Pairs a dying allocation's memory cell with a compatible subsequent allocation for in-place reuse. |
| `#restitute(ValueId, NodeId, SymId)` | Restores untouched ownership along a fallible error arm without a speculative pre-call `#dup`. |
| `#dismantleTake(ValueId, int, int, ValueId)` | Moves a field directly out of a dying aggregate without cloning it. |
| `#dropResidual(ValueId, int)` | Drops remaining un-taken slots of a dismantled aggregate and releases the shell. |

Three classical Perceus mechanisms form Zed's safety floor:

1. **Precise Last-Use Drop Insertion (`rc_liveness.zed`, `rc_insert.zed`):** Backward liveness computes the exact program point where each owned value is last needed on every control-flow branch. Unused bindings are dropped immediately upon entering a branch where they are dead—never held alive until lexical scope exit.
2. **Drop Specialization & Iterative Reclamation (`zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed`):** When a unique (`rc == 1`) value is dropped, its children are reclaimed iteratively via `s1_rc_drop_iter` (preventing call-stack overflow on deep lists or trees), and specialized drop paths avoid dynamic dispatch for known layouts.
3. **Reuse Analysis / Functional-But-In-Place (FBIP) (`rc_reuse.zed`):** When a value dies at its last use and a later allocation in the same region requires a compatible layout, `run_module_reuse_pairing` replaces the `#drop` + allocation with `#tryReuse`. If `rc == 1` at runtime, the memory cell is overwritten in place with zero allocator traffic—turning pure functional updates (such as balanced tree rotations or record transforms) into in-place mutations.

### 1.2 Spatial & Temporal Safety Without Lifetime Annotations or GC Pauses

- **Zero Dangling Pointers & Zero Double-Frees:** Every heap object maintains an exact ownership count (`RcExact`: $\text{rc}(p) = \text{rootRefs}(E, p) + \text{heapRefs}(H, p)$), verified structurally by `zed/selfhost/zir/rc_verify.zed` and `ir_verify_no_interior_uaf` (`verify/lean/BorrowedInteriorPtrRcSound.lean`).
- **Construction-Rank Acyclicity (Zero Reference Cycles):** Zed has no mutable references and no interior mutability (`RefCell`/`IORef`). Every heap cell is constructed strictly after all children it points to (`HeapDAG`: $\forall p, c.\; \text{ChildEdge}(H, p, c) \implies c < p$, mechanized in `verify/lean/PerceusNoAliasStaticReuseSound.lean`). Reference cycles are impossible by construction, so Perceus never leaks cyclic graphs and never needs a backup cycle collector. Graph-shaped or cyclic domain data is modeled explicitly via arenas and generational ID tables (`design/05-compilation-and-runtime/01-zir-and-memory.md` §2.6).
- **Zero GC Pause Times:** There is no stop-the-world tracing phase, no mark/sweep heap traversal, and no nondeterministic finalizer queue. Reclamation cost is strictly bounded and proportional only to the objects actually dying at that program point.

### 1.3 Zero `libc` `malloc`/`free`: Pure-Zed Segregated Slab Allocator & Page Pool

Compiled Zed binaries link against the pure-Zed Zero-C-Shim runtime (`libzed_rt_pure.a`), with **zero dependency on `libc` `malloc`/`free`**. Dynamic memory is managed directly over raw OS virtual memory syscalls (`__rt_sys_mmap`, `__rt_sys_munmap`, `__rt_syscall6`) using a `mimalloc`/`jemalloc`-inspired segregated slab allocator:

- **Homogeneous Per-Size-Class 64 KiB Slabs & Page-Aligned Slab Headers (`s1_abi_slab_pool.zed`, `s1_abi_slab_tls.zed`):** Each 64 KiB slab is dedicated to a single size class, storing `(size_class, live_count, local_free, atomic remote_free, owner_tid)` once at the 64 KiB-aligned slab header (`ptr & ~65535`). When `live_count` drops to `0`, empty slabs are either recycled across size classes or purged back to the OS via `madvise(MADV_DONTNEED)` / `munmap` — preventing permanent high-water-mark RSS retention and cross-class external fragmentation. Partial slabs of exiting threads transfer cleanly to a global partial-slab list with zero orphaned bump tails.
- **Compact `16 B` Release Object Header (`zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed`):** Because `size_class` lives once per 64 KiB slab, every mortal release allocation carries just two 64-bit header words immediately before `ptr` (`0 B` for `#card1Linear` headerless values):
  - `ptr - 16`: `rc` (`1` on fresh allocation; `-1` for immortal static constants; intrusive freelist link when free).
  - `ptr - 8`: `S1RcHdr.meta` packing `(kind:3, aux12:12, hi48:48)` via `slab_meta_pack`.
  - Under opt-in `--valgrind-slab` / `ZED_RT_STRICT=1`, debug builds layer `Z13_HDR_MAGIC` (`6499034978852458307`) integrity tags and 16 B `NOACCESS` redzones with zero overhead in default release builds.
- **Fine-Grained Sub-Power-of-2 Size Classes Through `4–8 KiB` (`≤ 12.5%–20%` Max Internal Waste):** Payloads route through 16 B-spaced classes up to `128 B` (`16, 32, 48, 64, 80, 96, 112, 128 B`) and four sub-steps per power of two through `4–8 KiB` (`160, 192, 224, 256, 320, …, 1280, 1536, 1792, 2048, 2560, 3072, 3584, 4096 B`) — closing the `1 KiB .. 4 KiB` page cliff and aligning `≥ 64 B` slots cleanly to 64 B cache lines to eliminate false sharing and L1 line splits.
- **Lock-Free Per-Thread Local & Per-Slab `remote_free` Stacks:** Same-thread allocations and frees execute lock-free, atomic-free LIFO pops/pushes (`slab_alloc_raw_uninit` + leaf-drop fastpath). Cross-thread frees push directly onto the owning slab's atomic `remote_free` stack in one lock-free CAS/exchange (zero global bucket spinlocks) and are harvested in batch by the owning thread on slow-path pop.
- **Half-Step Anonymous Page-Pool Buckets (`4 KiB .. 256 KiB`):** Medium buffers from `4 KiB` through `256 KiB` pool across half-step buckets (`4K, 6K, 8K, 12K, 16K, 24K, 32K, 48K, 64K, 96K, 128K, 192K, 256K` — capping internal waste at `≤ 25%`, with `MADV_DONTNEED` zeroing on recycled `≥ 64 KiB` buffers) before switching to exact 4 KiB page-aligned `mmap`/`munmap` above `256 KiB`.

### 1.4 Exact Last-Use Deallocation vs. Lexical Scope Exit & Tracing GC

In C++ and Rust (RAII / `Drop`), values stay alive until the closing `}` of their lexical scope unless manually moved or `drop()`ped. In Go, Java, and JavaScript (tracing GC), dead objects linger until the collector runs. In Zed, **exact last-use deallocation** frees—or hands directly to `#tryReuse`—the instant the final use completes, minimizing peak RSS and keeping hot slab cells in L1/L2 cache:

```mermaid
%%{init: {'sequence': {'wrap': true, 'width': 220, 'boxMargin': 12}}}%%
sequenceDiagram
    participant Code as Execution Timeline
    participant Zed as Zed (Exact Last-Use Perceus)
    participant RAII as C++ / Rust (Lexical RAII)
    participant GC as Go / Java / JS (Tracing GC)

    Code->>Zed: Allocate buffer A (rc = 1)
    Code->>RAII: Allocate buffer A
    Code->>GC: Allocate buffer A
    Code->>Zed: Final read of A → immediate drop / in-place reuse
    Note over Zed: A is freed or reused NOW (min peak RSS)
    Code->>RAII: Final read of A (still held in scope)
    Code->>GC: Final read of A (unreachable, still resident)
    Code->>Zed: Heavy loop / allocate B (reuses A's hot cache line)
    Code->>RAII: Heavy loop / allocate B (A + B both live)
    Code->>GC: Heavy loop / allocate B (A + B both live)
    Code->>RAII: Scope exit "}" → Drop A
    Code->>GC: Later GC cycle → Mark & Sweep A (pause / overhead)
```

---

## 2. Static Perceus Partial Evaluation & Ownership Optimization (`UMP-1A`, `UMP-1B`, `UMP-2`)

When a value must materialize on the heap (`Placed::Heap`), classical Perceus still pays for defensive runtime checks on every linear update (`load rc; cmp rc, 1; jne cow_clone`), reuse site (`TryReuse`), field move (`DismantleTake`), and `Drop` (`dec rc; jz slow_free`). **Static Perceus Partial Evaluation** compiles those checks away whenever uniqueness or sharing is statically decidable.

### 2.1 The `StaticCard` Semilattice & $O(V + E)$ Forward Analysis (`UMP-1A`)

Zed's memory planner (`zed/selfhost/zir/memory_plan{,_eval,_ops,_rc,_ctrl}.zed`) assigns every ZIR `ValueId` an element in the bounded height-2 monotone join-semilattice `StaticCard`:

```mermaid
%%{init: {'flowchart': {'wrappingWidth': 320, 'padding': 16, 'nodeSpacing': 32, 'rankSpacing': 40}}}%%
flowchart TB
    DYN["`**Dynamic (rc ≥ 1)**
    *Top: Standard Perceus RC & CoW*`"]
    UNIQ["`**Unique (rc == 1)**
    *Unconditional in-place update & drop&#95;unique*`"]
    BORR["`**Borrowed**
    *Read-only dominated view: 0 Dup, 0 Drop*`"]
    SHRD["`**KnownShared (rc ≥ 2)**
    *Branchless rc -= 1, 0 free branch*`"]
    SCAL["`**Scalar (Unboxed / Unreachable)**
    *Bottom: Identity element for join*`"]

    SCAL --> UNIQ
    SCAL --> BORR
    SCAL --> SHRD
    UNIQ --> DYN
    BORR --> DYN
    SHRD --> DYN
```

The join operator $\sqcup$ is commutative, associative, and idempotent (`Unique` $\sqcup$ `Unique` = `Unique`, `KnownShared` $\sqcup$ `KnownShared` = `KnownShared`, `Borrowed` $\sqcup$ `Borrowed` = `Borrowed`, `Scalar` is the identity element, and any distinct heap cardinalities join to `Dynamic`).

The forward analyzer walks the RVSDG in $O(V + E)$ time across `Prim`, `Gamma`, `Theta`, `ElseHandle`, `ParFork`, and `Apply`:

- Fresh allocations (`ArrayMake`, `MapMake`, `SetMake`, `RecordMake`, `TupleMake`, `ClosureMake`, unique-producing primitives) start at `Unique`.
- Linear mutators consuming a `Unique` container produce a `Unique` result with zero runtime refcount checks.
- `RcOp::Dup(v)` demotes `v` from `Unique` to `KnownShared` (or `Dynamic` across control joins).
- `Gamma` branches use an **$O(\text{touched})$ undo-log rollback** instead of cloning the full environment map per branch, guaranteeing strict $O(V + E)$ scaling even on deep branch trees.
- `Theta` loop-carried slots converge in at most 2 iterations per slot: a freshly allocated accumulator threaded linearly through a loop body remains `Unique` on every iteration.
- `ParFork` barriers conservatively demote cross-thread shared values (respecting `SharePlan` / `RC_ATOMIC_BIT`).

### 2.2 Post-Perceus Check Elision, Unconditional `rc == 1` Shims & Static RC Elision Passes

Once `verify_memory_plan_cert` returns `Grade::Proved`, codegen lowers each operation directly according to its certified `StaticCard`:

| Operation | `Dynamic` Lowering | Certified `Unique` ($\text{rc} = 1$) Lowering | Certified `KnownShared` ($\text{rc} \ge 2$) |
| --- | --- | --- | --- |
| Linear mutators (`ArrayPush`, `ArraySet`, `MapSet`, `MapRemove`, `SetInsert`, `SetRemove`, `RecordWith`) | Load `FLAT_RC_OFF`, `cmp rc, 1`, cold CoW clone block | **Elide RC load, branch, and CoW slow block** — direct in-place mutation | Skip `rc == 1` check; allocate fresh |
| `RcOp::Drop(v)` | Load `rc`, decrement, branch on `0` to recursive free | **Unconditional `zed_rt_drop_unique`** (zero `rc` branch) | **Branchless decrement**: `select(rc == -1, rc, rc - 1)` (never frees) |
| `RcOp::TryReuse` | Runtime `rc == 1` check + CoW alloc/free fallback | **Unconditional in-place overwrite** (`zed_jit_*_reuse_unique_owned`) | Direct `dec_rc` + allocate |
| `RcOp::DismantleTake` | Runtime `rc == 1` check + conditional `inc_rc` | **Unconditional move-out** (`zed_jit_*_take_unique_owned`) | Load + `inc_rc` |
| `RcOp::DropResidual` | Runtime `rc == 1` check on shell | **Unconditional residual slot drop + free** (`zed_jit_drop_residual_unique_owned`) | Bare `rc -= 1` |

Six unconditional `rc == 1` Perceus shims (`zed/selfhost/codegen/rt_ump_fast.zed`) eliminate dynamic checks across tuple/record/atom reuse, take, and residual drop (`zed_jit_tuple_reuse_unique_owned`, `zed_jit_record_make_reuse_unique_owned`, `zed_jit_atom_wrap_reuse_unique_owned`, `zed_jit_tuple_take_unique_owned`, `zed_jit_record_take_unique_owned`, and `zed_jit_drop_residual_unique_owned` via `direct_field_drop_mask`).

Alongside `StaticCard` elision, Zed's static checker and IR optimizer eliminate RC traffic across seven complementary passes:

| Extension | Implementation Path | Exact Runtime Benefit |
| --- | --- | --- |
| **Interprocedural Borrowed Parameters** | `zed/selfhost/zir/rc_borrow.zed`, `ir_opt_rc_borrow_param.zed` | Greatest-fixpoint analysis identifies read-only, non-escaping RC parameters and elides matched caller `s1_rc_dup` + callee `s1_rc_drop`, saving $2k$ RC ops per call (`ZeroAliasBorrowInferSound.lean`). |
| **Borrowed ADT / Match Payloads** | `ir_opt_adt_borrow_match.zed` | Elides redundant `s1_rc_dup(payload)` + `s1_rc_drop(payload)` pairs on ADT/tagged-union payload loads across read-only `match` arms whenever the outer ADT stays live and unmutated. |
| **Immortal / Static Constants (`rc = -1`)** | `s1_abi_slab_rc.zed` (`slab_const_is_immortal_leaf`), `PERCEUS_RC_IMMORTAL = -1` | Constant literals and non-escaping stack closures carry `rc = -1`; `dup`/`drop` skip memory writes entirely (zero cache-line dirtying, zero atomic traffic). |
| **Generalized Outcome-Disjoint Restitution & Tree Reuse** | `zed/selfhost/zir/rc/outcome_disjoint.zed` (`OutcomeDisjointRestitution`) | Fallible updates like `xs.set(i, v) else #outOfBounds -> @sentinel xs` pass `xs` at `rc == 1` with zero speculative `#dup`; `#restitute` restores ownership along the error arm, preserving `TryReuse` / `DropResidual` on recursive trees. |
| **Region-Dominated Borrow & `Card == 1` Headerless Values** | `zed/selfhost/opt/rc_specialize/`{ `region_borrow`, `card1_elision` }`.zed` | Replaces $2K$ `dup`/`drop` pairs across dominated `ParFork`/`Gamma` read consumers with `0` interior RC ops, and strips the `S1RcHdr` (`16 -> 0 B`) on non-escaping linear `#card1Linear` heap cells (`BeyondPerceusSound.lean`). |
| **Static `UNIQ=1` CoW Elision & Preheader Hoisting** | `ir_opt_arr_uniq.zed`, `ssa_ump_elide.zed` | Deletes runtime `rc == 1` checks and cold clone blocks for certified unique arrays, hoisting `rc == 1`, `len`, and `data_p` out of counted loops. |
| **Low-ZIR Final RC Peephole, Loop Hoist & Slab Fastpath** | `low_zir_peephole_cfg_rc.zed`, `zed/selfhost/opt/lowzir_peep/`{ `rc_loop_hoist`, `slab_bump_fastpath`, `fat_slice_sroa`, `tagged_union_niche` }`.zed` | Cancels adjacent `dup`/`drop` pairs, elides immortal-const RC calls, hoists loop-invariant RC checks, and lowers hot slab bump allocations directly in Low-ZIR (`@cryptosafe`-safe, gated by `ir_validate`). |

### 2.3 Polyvariant Perceus Ownership Specialization (`UMP-2`)

A helper called from both a fresh `Unique` site and an aliased site would normally force one monomorphic `Dynamic` signature. `zed/selfhost/opt/rc_specialize/` solves this via **polyvariant ownership specialization** under strict code-size budgets (`DEFAULT_MAX_CLONES_PER_FUNC = 4`, `DEFAULT_MAX_CALLEE_NODES = 128`, profitability check, and self-recursive call remapping):

<pre><code>SCALE_FACTOR = 3;

<i>// One ordinary helper function — called with both Unique and aliased arrays.</i>
push_scaled(xs: [<b>int</b>], n: <b>int</b>) -&gt; [<b>int</b>] = <b>loop</b> i {
  <b>initial</b> .acc = xs;
  <b>while</b> i &lt; n;
  .acc' = .acc.push(i * SCALE_FACTOR);
}.acc;

<i>// Call site 1: `[]` is statically Unique -&gt; routed to certified `Unique` clone</i>
<i>// (zero `rc == 1` load, zero CoW branch inside the loop).</i>
fresh_run(n: <b>int</b>) -&gt; [<b>int</b>] = push_scaled([], n);

<i>// Call site 2: `base` is returned alongside the result -&gt; routed to safe `Dynamic` clone.</i>
shared_run(base: [<b>int</b>], n: <b>int</b>) -&gt; ([<b>int</b>], [<b>int</b>]) = (base, push_scaled(base, n));</code></pre>

Inside the specialized `Unique` clone, `plan_static_memory_with_seeds` seeds `xs` as `StaticCard::Unique`, verifies inductive invariance across recursive and loop back-edges (`verify_param_seeds_inductive`), and eliminates the CoW slow path completely—while `shared_run` continues to call the safe `Dynamic` clone.

### 2.4 Single-RC Collection Borrowing, Auto Swap-Out (`cs[c]*.method(...)`) & `@inPlace` (FIP)

1. **Single-RC Collection Element Borrowing:** An element's presence inside a live, unmutated collection *already* counts as its reference:
   - `ir_opt_arr_borrow_read.zed` rewrites `s1_arr_get_{unchecked,checked}` + paired `s1_rc_drop` into zero-RC **`s1_arr_get_{unchecked,checked}_borrowed`** (`s1_abi_arr_str_math.zed`).
   - `ir_opt_map_borrow_read.zed` rewrites `s1_map_get` / `s1_map_index_get` + paired drop into zero-RC **`s1_map_{get,index_get}_borrowed`** (`s1_gap_map_borrow.zed`).
   - Because Zed has no interior mutability, borrowed reads compose transitively across nested structures like `[Map(Utf8String, [T])]` (`grid[i]` -> `m[key]` -> `bucket[j]`) with **zero per-element `dup`/`drop` churn**, provided every owning ancestor stays live and unmutated, the borrowed reference never escapes, and every control exit has a balanced drop (`BorrowedInteriorPtrRcSound.lean`).

2. **Nested Container Auto Swap-Out (`cs[c]*.method(...)` — `auto_swapout_plan.zed`, `W107AutoSwapOutRc1Sound`):** Naively reading an inner container (`inner = cs[c]; inner = inner.push(v); cs = cs.set(c, inner)`) bumps `inner.rc` to `2`, forcing a spurious deep copy. Whenever outer `cs` is unique (`rc == 1`) and non-aliasing is proved, nested `cs[c]*.method(args...)` (and multi-level `grid[r][c]*.push(v)` inside-out) lowers into a three-step swap-out protocol:

| Runtime Operation | Role in Lowered `cs[c]*.method(args...)` | Perceus RC & Safety Effect |
| --- | --- | --- |
| `s1_arr_take_slot(cs, c)` | Moves the element handle out of slot `c` into the receiver register and writes an immortal non-RC sentinel (`0`) into slot `c`. | `0` increments: element enters `.method(...)` at **`RC == 1`**, enabling `0`-CoW in-place mutation and FIP struct reuse. |
| `s1_arr_put_slot(cs, c, elem')` | Normal-exit commit: stores `elem'` back into slot `c`, overwriting the sentinel. | Exact RC conservation (`rc(elem') == 1`); slot `c` is repopulated before `cs` is next observed. |
| `s1_arr_restore_slot(cs, c, saved)` | Failure/unwind restitution: restores `saved` into slot `c` on any failure atom, early `return`/`break`, or stop-release unwind. | Zero observable sentinels, zero leaks, zero double-frees (`live_objects() == 0`). |

<pre><code><b>struct</b> Chunk { buf: [<b>f64</b>], count: <b>int</b> }

Chunk.push_val(v: <b>f64</b>) -&gt; Chunk = <b>this</b> <b>with</b> {
    buf = <b>this</b>.buf.push(v),
    count = <b>this</b>.count + 1,
};

update_nested(grid: [[<b>f64</b>]], chunks: [Chunk], c: <b>int</b>, v: <b>f64</b>) -&gt; ([[<b>f64</b>]], [Chunk]) {
    res = <b>loop</b> i {
        <b>initial</b> .g = grid;
        <b>initial</b> .cs = chunks;
        <b>while</b> i &lt; 1;
        .g[c]*.push(v);         <i>// inner `[f64]` enters `.push` at `RC == 1` (0 CoW copies)</i>
        .cs[c]*.push_val(v);    <i>// `Chunk` enters `.push_val` at `RC == 1` (FIP reuse)</i>
    };
    (res.g, res.cs)
}</code></pre>

3. **Opt-In `@inPlace` (FIP) Verification (`fip_inplace_contract.zed`, `ir_opt_inplace_contract.zed`, `ir_opt_fip_reuse.zed`):** Annotating a hot function with `@inPlace` turns FBIP in-place reuse into a **hard compile-time contract**. The verifier statically proves every update operates on `Card == 1` and every allocation pairs with a dominated `ReusePair`, rejecting accidental aliasing with an exact `InPlaceWitness` (`#escapedToReturn`, `#capturedInClosure`, `#aliasedByConsumer`, `#storedInSharedContainer`, `#parBranchShared`). Unannotated functions fall back cleanly to CoW.

---

## 3. Inter-Procedural Placement Collapse, Packed Layouts & Cross-Boundary Ownership (`UMP-3A`, `UMP-3B`)

### 3.1 `StaticPlacement` Cost Hierarchy

Values that do not vanish through stream fusion descend the `StaticPlacement` hierarchy (`zed/selfhost/zir/memory_plan.zed`, `ir_opt_tier23_driver.zed`):

```mermaid
%%{init: {'flowchart': {'wrappingWidth': 260, 'padding': 16, 'nodeSpacing': 30, 'rankSpacing': 36}}}%%
flowchart LR
    R["`**Tier 1: Register (SROA)**
    0 B heap, 0 B stack, 0 RC`"] --> S["`**Tier 2: StackLocal**
    Frame-scoped, 0 RC header`"]
    S --> A["`**Tier 3: RegionArena / sret**
    Bump alloc, O(1) rewind, 0 RC`"]
    A --> H["`**Tier 4: Heap (Slab / Pool)**
    Borrowed → Unique → KnownShared → Dynamic`"]
```

1. **Inter-Procedural Scalar Replacement of Aggregates (`UMP-3A`, `Elided::Scalarized`):** Small non-escaping structs, tuples, records (`1..=16` fields), fixed-key small maps (`1..=8` constant scalar keys), tagged unions (`NichedI64`, `NichedPtr`, `NichedF64`), and closures across direct call boundaries or loop-carried `Theta` state flatten into unboxed scalar SSA registers and `GammaTupleSplitTree` returns (`zed/selfhost/opt/{interproc_sroa/,loop_record_sroa.zed,certify_inline_sroa.zed}`, certified by `verify_interproc_sroa_cert`) — delivering **`17.42x`** measured Core-0 PMU speedup on loop-carried SROA workloads and **`4.03x`** from `ParFork` scalar elision.

<pre><code><b>struct</b> PairStats { total: <b>int</b>, count: <b>int</b> }

<i>// Inter-procedural SROA flattens `PairStats` into two integer registers (0 B heap, 0 RC).</i>
step_stats(s: PairStats, v: <b>int</b>) -&gt; PairStats =
  PairStats(total: s.total + v, count: s.count + 1);

summarize(xs: [<b>int</b>]) -&gt; PairStats = <b>loop</b> i {
  <b>initial</b> .st = PairStats(total: 0, count: 0);
  <b>while</b> i &lt; xs.len;
  .st' = step_stats(.st, xs[i]);   <i>// statically total under `while i &lt; xs.len`</i>
}.st;</code></pre>

2. **Header-Free Stack-Local Placement (`Placed::StackLocal`):** Non-escaping fixed arrays and aggregates enclosed within a function or loop region allocate on the stack frame (`ir_opt_stack_local_arr.zed`) with zero RC header word and zero allocator traffic.
3. **Caller-Owned `sret` & Scoped Zero-RC Bump Arenas (`UMP-3B`, `Placed::RegionArena`):** `5..=16`-word return values use caller-owned `s1_tier3_sret_slot`, while non-escaping temporary subgraphs (such as intermediate ASTs) allocate via `s1_tier3_arena_alloc` and reclaim in $O(1)$ via `s1_tier3_arena_rewind` (`IR_BUMP_ARENA_RESET`) — formally proved in Lean 4 (`region_arena_bulk_drop_preserves_external`) to leave all external heap objects untouched.

### 3.2 Unboxed Packed Arrays, Hurwitz Algebras, `@dense` Bit-Packing, Inline SSO & Fast Tables

Heap headers and RC operations vanish completely for numeric, geometric, short-text, and bit-level data (`design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md`, `zed/prelude/rt_core/rt_packed_dense.zed`):

- **Option A Packed Primitives (`elem_rc = 0`):** Sub-byte primitives (`[bool]`, `[f4]`/`[fp4]`/`[nf4]`, `[u1..u7]`, `[i1..i7]`, `[int[0..=255]]`) default to 1-byte flat storage; wider primitives pack at exact `1`/`2`/`4`/`8`/`16 B` widths. Packed 4-byte `[f32]` (`S1_ARR_AUX_PACKED_F32`) lowers to native single-precision scalar and SIMD vectorization across ARM64 NEON `f32x4`, x86-64 AVX2 `f32x8`, RISC-V 64 RVV `e32`, and Wasm SIMD128 `f32x4`.
- **Contiguous Hurwitz Algebras (`elem_rc = 0`):** All three normed division algebras pack inline with zero boxing: `[complex(T)]` (`2x`), `[quat(T)]` (`4x`), and `[oct(T)]` (`8x` — `[oct(f64)]` is an exact 64-byte cache line).
- **`@unboxed` Flat Value Structs (`S1_ARR_AUX_UNBOXED`, `elem_rc = 0`) & Pointer-Shape Deduplicated Generics:** `@unboxed struct Vec3 { x: f32, y: f32, z: f32 }` stores `[Vec3]` contiguously inline with zero per-element heap boxes or RC ops; monomorphized generic structs (`struct Handle(T)`, `struct Assets(T)`) deduplicate method code across matching runtime word/RC shapes while isolating differing RC shapes.
- **Word-Granularity `@dense [T]` Bit-Packing (`S1_ARR_AUX_DENSE`, `1 <= W <= 63`):** Opt-in `@dense [bool]`, `@dense [f4]`, or `@dense [int[0..=7]]` packs elements LSB-first over owned native machine words (`64`-bit on 64-bit CPUs/Wasm, `32`-bit on 32-bit MCUs/GPUs):
  - **Zero-OOB Guard Word:** Any non-divisor straddling width adds a **`+1` zero guard word** (`alloc_words = data_words + 1`), formally proving branchless 2-word aligned loads (and single unaligned 64-bit loads for `W <= 57`) **never** read past owned memory.
  - **Canonical Tail-Zero Invariant:** Every padding bit at `b >= len * W` and in the guard word is strictly `0`, enabling mask-free word-wide `==`, hashing, bitwise ops, and hardware `popcount`.
- **14-Byte Inline SSO `Word` Codec & 112-Bit Register Slicing (`zed/selfhost/codegen/nan_and_sso/sso_word.zed`):** Packs `0..=14`-byte UTF-8 strings (`tag::SMALL_STR = 6`) and byte sequences (`tag::SMALL_BYTES = 7`) directly inside Zed's 16-byte `Word` with **zero heap allocation**, **zero RC traffic**, and $O(1)$ 2-word equality — falling back to heap ropes/buffers at `>= 15` bytes.
- **SIMD Tag-Window `FlatMap` & Radix-16 Persistent `PMapBTree` (`zed/selfhost/ds/fast_tables/`):** Hybrid 16-slot SIMD tag-window `FlatMap` (SwissTable control-byte window + F14 1-bit home-bucket overflow-mark) achieving **`87.5%` (`7/8`) max load factor with zero tombstones** (`swiss_f14_map.zed`), paired with a cache-line-packed **radix-16 persistent `PMapBTree`** (`kary_btree.zed`, asymmetric right-edge split, Graefe bulk loading, and iterative `RC == 1` updates).

### 3.3 Cross-Dylib Perceus Preservation (`ZABI v1`) & Zero-Copy `@borrowed` C-FFI

- **`ZABI v1` Shared `ZedRtContextV1` (`zabi_v1_plugin_abi.zed`, `zabi_w101_perceus_boundary.zed`):** Dynamic libraries (`.so`/`.dylib`/`.dll`, including `zedc-cross`'s orthogonal `libzed_{be,os}_*` backends and user `DynLib` modules) execute `__zed_zabi_v1_init(ZedRtContextV1*)` on load to bind the host's single Perceus allocator and RC table. Ownership modes (`#ownOwned`, `#ownBorrowed`, `#ownFip`), immortal constants (`PERCEUS_RC_IMMORTAL = -1`), 64-bit borrow masks, and `RC == 1` reuse tokens (`OP_REUSE_{ACQUIRE,XFER,CONSUME}`) are conserved across dylib boundaries (`zabi_rc_conservation_proof.lean`, `zabi_borrow_mask_sound_proof.lean`; see [Dynamic Libraries & `ZABI v1`](Dynamic-Libraries)).
- **Zero-Copy `@borrowed` C-FFI (`borrowed_slice_ffi.zed`, `borrowed_dense_ffi.zed`):** Passing `Bytes`, `Utf8String`, Option A packed primitives, Hurwitz arrays, or `@unboxed [T]` to `@foreign("c", ...)` via `@borrowed` loans `(const T *ptr, size_t len)` directly with **zero copies and exact RC invariance** (`rc_after == rc_before`, transparently flattening persistent `S1_ARR_AUX_WIDE_TRIE` views with immediate cleanup), while foreign kernels returning arrays allocate fresh `rc == 1` unique out-buffers eligible for Perceus reuse. Opt-in `@dense [T]` borrows strictly as raw bytes `(const uint8_t *ptr, size_t byte_len)` excluding padding and the guard word; typed element-pointer borrows on `@dense [T]` fail closed with `E_DENSE_ELEM_PTR_BORROW`.

<pre><code><b><i>@unboxed</i></b>
<b>struct</b> Vec3 { x: <b>f32</b>, y: <b>f32</b>, z: <b>f32</b> }

<b><i>@foreign</i></b>("c", "vec3_dot_sum")
vec3_dot_sum: (<b><i>@borrowed</i></b> a: [Vec3], <b><i>@borrowed</i></b> b: [Vec3]) -&gt; <b>f32</b> <b>with</b> <b>commutes</b>(<b>#all</b>);

<b><i>@foreign</i></b>("c", "fp4_dot")
fp4_dot: (<b><i>@borrowed</i></b> w: <b><i>@dense</i></b> [<b>f4</b>], n: <b>u64</b>, <b><i>@borrowed</i></b> x: [<b>f32</b>]) -&gt; <b>f32</b> <b>with</b> <b>commutes</b>(<b>#all</b>);</code></pre>

---

## 4. Cross-Function Producer/Consumer Fusion & Algebraic Deforestation (Laws `M1`–`M6`)

The fastest allocation is the one that never happens. Because Zed guarantees **zero value aliasing**, a non-escaping intermediate collection produced by stage $A$ and consumed exclusively by stage $B$ has no external observers during $A$'s execution. Zed's fusion passes (`ir_opt_stream_fuse.zed`, `ir_opt_v7_deforest.zed`, `ir_opt_v11_loop_fusion_scev.zed`, `zed/selfhost/opt/{cross_fn_fuse,carrier_fuse,codec_fuse,sm_fuse,online_reduce_fuse}/`) deforest entire multi-stage producer/consumer chains—iterating up to a fixed point (`SF_K[#max_rounds] = 4`)—into **single-pass, register-only loops** (`Tier 0`).

### 4.1 Pipeline Deforestation (`for`, `.where`, `.map`, `.foldl`, `><`)

<pre><code><i>/// Multi-stage array pipeline: generate -&gt; filter (.where) -&gt; transform (.map) -&gt; fold (.foldl).</i>
<i>/// Zed's UMP + `ir_opt_stream_fuse` fuses all stages into a single zero-allocation register loop.</i>
sum_even_squares(n: <b>int</b>[0..=100000]) -&gt; <b>int</b> {
    nums = <b>for</b> i <b>in</b> 0..&lt;n { i + 1 };
    evens = nums.where(x -&gt; x <b>mod</b> 2 == 0).orderedValues;
    evens.map(x -&gt; x * x).orderedValues.foldl(0, (acc, v) -&gt; acc + v)
}

<i>/// Deterministic balanced-tree reduction (`&gt;&lt;`) with zero intermediate materialization:</i>
sum_scaled(xs: [<b>f64</b>], scale: <b>f64</b>) -&gt; <b>f64</b> =
    xs.map(x -&gt; x * scale).orderedValues &gt;&lt; (+) <b>else</b> <b>#empty</b> -&gt; <b><i>@sentinel</i></b> 0.0;</code></pre>

```mermaid
%%{init: {'flowchart': {'wrappingWidth': 360, 'padding': 16, 'nodeSpacing': 28, 'rankSpacing': 36}}}%%
flowchart TD
    subgraph Unfused["Naive Execution (Other Languages: 3 Heap Allocations)"]
        U1["`**Stage 1:** for i in 0..n (Heap Alloc Array 1)`"] --> U2["`**Stage 2:** .where(even) (Heap Alloc Array 2)`"]
        U2 --> U3["`**Stage 3:** .map(x × x) (Heap Alloc Array 3)`"]
        U3 --> U4["`**Stage 4:** .foldl(0, +) / &gt;&lt; (+) (Read &amp; Free 3 Arrays)`"]
    end

    subgraph Fused["Zed UMP + Stream Fusion / Deforestation (0 Heap Allocations)"]
        F1["`Init: i = 0, acc = 0 (CPU Registers)`"] --> F2{"`i &lt; n ?`"}
        F2 -- "Yes" --> F3["`x = i + 1; check (x mod 2 == 0)`"]
        F3 -- "Match" --> F4["`acc = acc + (x × x); i = i + 1`"]
        F3 -- "Skip" --> F5["`i = i + 1`"]
        F4 --> F2
        F5 --> F2
        F2 -- "No" --> F6["`**Return acc** (0 B Heap, 0 RC Ops)`"]
    end

    Unfused -. "Compile-Time Algebraic Deforestation" .-> Fused
```

### 4.2 Algebraic Cross-Function Laws (`M1`–`M6`: `UMP-4`, `UMP-5`, `UMP-8`)

Unlike `ArrayPush`, `Map.set(k, v)` can overwrite an earlier binding and `Set.insert(x)` deduplicates equal elements. Eliding an intermediate map, set, or codec buffer across function boundaries is sound **only** when an independently checkable algebraic law guarantees exact equivalence:

- **Law M1 — Injective-Key Map Elimination (`0 B` heap):** When producer $A$ proves all emitted keys $k_0, k_1, \dots$ are pairwise distinct (e.g., affine monotone counter $k = a \cdot i + b$ with $a \neq 0$, distinct literal tags, or a `domains` injectivity witness) and consumer $B$ folds entries with a commutative, associative operator (or in emission order), the map vanishes:

<pre><code>build_indexed_scores(n: <b>int</b>) -&gt; <b>Map</b>(<b>int</b>, <b>int</b>) = <b>loop</b> i {
  <b>initial</b> .m = <b>Map</b>();
  <b>while</b> i &lt; n;
  .m' = .m.set(i * 4 + 1, i * 3);
}.m;

<i>// Certified Law M1 fusion lowers `build_indexed_scores` + `&gt;&lt; (+)` to a single register loop (0 B heap):</i>
sum_scores(n: <b>int</b>) -&gt; <b>int</b> = (build_indexed_scores(n).values &gt;&lt; (+)) <b>else</b> <b>#empty</b> -&gt; <b><i>@sentinel</i></b> 0;</code></pre>

- **Law M2a — General-Key Point-Query / Last-Write-Wins (`0 B` heap):** When consumer $B$ observes map $m$ only via bounded loop-invariant point lookups $m[q_1], \dots, m[q_r]$ ($r \le 8$) — **even when producer $A$ emits colliding keys** (`i mod 8`) — the map collapses to direct register last-write-wins (`if i mod 8 == q then xs[i] else .found`).
- **Laws M2b & M2c — Homomorphic Map-Reduce & Key-Preserving Pipeline Fusion:** When producer $A$ accumulates `m[k] = (m[k] else #notFound -> @sentinel z) ⊕ delta` and consumer $B$ reduces values via a homomorphism $h(a \oplus b) = h(a) \otimes h(b)$ with $h(z) = e_\otimes$ (Law M2b), or chains key-preserving `.where` / value-map / injective-rekey stages (Law M2c), intermediate maps vanish into a single fused pass.
- **Law M3 — Set Idempotent-Monoid Reduction (`0 B` heap):** When producer $A$ builds `Set(T)` and consumer $B$ folds with a commutative, associative, idempotent operator (`min`, `max`, `|`, `&`, `||`, `&&`, `.any`, `.all`, `.contains(q)`), duplicate insertions are algebraically invisible ($x \oplus x = x$) and the set vanishes into a scalar accumulator.
- **Law M4 — Cross-Function State-Machine Product Fusion (`0 B` buffer + `EarlyStop`):** Co-specializing a pure push automaton producer $S_A$ with a consume automaton $S_B$ supporting `EarlyStop(r)` (`find`, `takeWhile`, failure atoms) produces one flat product `Theta` loop over $S_A \times S_B$, eliminating the intermediate buffer and halting the producer immediately on the first match.
- **Law M5 — Universal Multi-Carrier Deforestation (`carrier_fuse`, `stream_bridge`):** Arrays/lists, `Utf8String` ropes, `Bytes`, and streams (`::bytes`, `::chars`, `::lines`) obey the same Tier-0 contract: slices fold algebraically (`slice(slice(x, a, b), c, d) -> slice(x, a + c, min(a + d, b))`, `len(concat(a, b)) -> len(a) + len(b)`), and non-escaping carriers hoist straight into the consumer's `Theta` loop.
- **Law M6 — Multi-Stage Allocation-Less Codec Composition (`codec_fuse`, `UMP-8`):** Composes arbitrarily many 1-to-N producers (RLE expansion, unescaping, delimiter splitting) and N-to-1 stateful consumers (hex decoding, 7-bit varint, TLV frame parsing) across $S_1 \triangleright S_2 \triangleright \dots \triangleright S_k \triangleright \text{Sink}$ into one flat `Theta` loop paired with `UMP-3A` SROA on emitted structs—preserving `#badEncoding`/`#truncated` error order, `@fuel(n)` accounting, and `@cryptosafe` barriers:

<pre><code><b>type</b> Frame = { tag: <b>int</b>, payload_sum: <b>int</b> };

<i>// Stage 1 (2-to-1 hex) ▷ Stage 2 (N-to-1 TLV structs) ▷ Stage 3 (filter + sum):</i>
<i>// Law M6 + UMP-3A SROA fuse all three into 1 register-only loop (0 B intermediate Bytes or [Frame]).</i>
process_wire(raw: <b>Bytes</b>, want: <b>int</b>) -&gt; <b>int</b> =
  sum_tagged(parse_frames(decode_hex(raw)), want);</code></pre>

### 4.3 Lifted Algebraic Morphism & Physical-Layout Reasoning Layer

Beyond pairwise producer/consumer rules, Zed lifts **all morphism, collection-algebra, layout, and ordering operations** into one unified declarative operator graph before committing any physical allocation or memory representation—decoupling the user's **logical view** from the compiler's **materialized physical storage**:

```mermaid
%%{init: {'flowchart': {'wrappingWidth': 440, 'padding': 16, 'nodeSpacing': 32, 'rankSpacing': 40}}}%%
flowchart TD
    LV["`**User Logical View**
    Sets, Maps, Remaps, Tensors/Arrays, Wavefront DPs, Keyspace Orders`"] --> LMG["`**Lifted Declarative Morphism Graph**
    Set Algebra · Map Image · Remaps · Dim Permutations π · Lazy SortedIndex`"]
    LMG --> FUSE{"`**All Consumers Fuse**
    with 0 B Materialization?`"}
    FUSE -- "Yes" --> T0["`**Tier 0: Zero-Alloc Fused Stream**
    Register-Only Loop, 0 B Heap, 0 RC`"]
    FUSE -- "No (Materialize)" --> PLAN["`**Global Physical Layout Optimizer**
    Row/Col Swap π · AoS ↔ SoA · Value-Less Set(K)
    CoW Diff Overlay · SIMD / Cache-Line Alignment (16 / 32 / 64 B)
    Lazy O(1) SortedIndex & Derived-Map Sharing`"]
    PLAN --> PERC["`**Unified Extended-Perceus Lifetime Calculus**
    Per-Column / Per-Overlay / Per-SortedIndex Exact Last-Use Reclaim
    RC == 1 In-Place Reuse & Zero-Atomic Parallel Read Phases`"]
```

This unified lifted layer operates under four sound invariants (certified by semantic equivalence $\text{denote}(\text{physical\_plan}) \equiv \text{denote}(\text{logical\_morphism\_graph})$):

1. **Zero-Allocation Fusion First:** Set operations (`union`, `intersect`, `difference` uniformly over equally-typed `Set(K)` values and `Map(K, V)` keyspaces), map image / unique-values extraction (remapping $k \to v$ onto $v$ and dropping original keys into a value-less `Set(V)`), multi-level keyspace remaps, filters, and reductions compose directly in the lifted graph and stream without materializing intermediate collections whenever a consumer accepts streaming input.
2. **Logical View Decoupled from Optimal Physical Storage:** Because Zed separates logical indexing from underlying physical layout, the compiler freely chooses the fastest physical representation across the whole consumer graph with zero change to observable semantics:
   - **Tensor, Array & Wavefront DP Dimension Reordering:** Automatic row-major $\leftrightarrow$ column-major transposition, dimension permutation $\pi$, and tiled/wavefront blocking for multi-dimensional arrays, tensors, and dynamic-programming recurrences to maximize L1/L2 cache coherency and contiguous SIMD auto-vectorization.
   - **AoS $\leftrightarrow$ SoA Transposition & Alignment:** Automatically transposes Array-of-Structs (`[Struct]`) into Struct-of-Arrays column buffers when consumers scan subsets of fields or vectorize across hot numeric lanes, enforcing optimal packing and SIMD/cache-line alignment (`16 B`/`32 B`/`64 B`).
   - **Value-Less `{k -> k}` Materialized Sets:** Semantically models `Set(K)` as the identity map $\{k \to k\}$, while physically storing **zero value bytes** whenever a set materializes.
   - **Heuristic CoW Diff / Overlay Views:** When Perceus indicates both old and new versions of a large struct or collection remain live (`rc > 1`) and only a sparse subset of fields/entries changes, the runtime constructs a compact diff/overlay view that reads unchanged fields through to the underlying buffer (properly sequenced after any next-value writes to eliminate races), switching cleanly to full CoW only when patch density and same-phase read frequency make lookup cost exceed copying.
3. **Lifted Lazy `SortedIndex` & Derived-Map Propagation:** Keyspace sort order is represented as a first-class order-permutation morphism inside the lifted graph—completely elided for order-insensitive consumers, computed lazily at most once on demand, reused in $O(1)$ for both ascending and descending traversal, and copied/shared automatically across derived maps that preserve the same keyspace.
4. **Unified Extended-Perceus Lifetime Calculus:** Every materialized store, individual SoA column, CoW overlay view, and cached `SortedIndex` participates as a first-class Perceus-owned object over exact consumer-graph lifetimes. A cached `SortedIndex` or unused SoA column is reclaimed immediately after its last consumer finishes, while surviving unique stores retain `RC == 1` in-place mutation and zero-atomic read-only parallel phases.

### 4.4 Default Optimization Policy, Codegen Fast Paths & `OptFallback` Telemetry

Zed enables **maximum optimization by default** across `zedc run`, `zedc build`, `zedc test`, JIT, and AOT (disabling UMP/fusion only when explicitly requested via `--opt off` / `-O0` for debugging or differential comparison). Building on `UMP-1..UMP-8`:

- **Nested-Record `Theta` SROA, Cold-Path Splitting, Lemire `fastmod`, & Direct-Array Lowering:** Recursively scalar-replaces nested loop-carried structs, splits cold allocation/error stubs off hot blocks, lowers hot integer remainders via 2-instruction Lemire `fastmod`, skips redundant `SeqOrderedValues` -> `PamSeq` conversion on known arrays (`O(1)` `0 B` `first`/`last`, `18.06x` faster `flatMap`), and pairs serial `ParBool` fast paths with 64B cache-padded `HeartbeatDeque` work-stealing slots and zero-copy tiled wavefront kernels.
- **Structured `OptFallback` Telemetry Ledger (`zedc opt-audit`, `zed/selfhost/opt/fallback_ledger/`):** Records every declined memory or optimization fast path across 11 typed `FallbackLoss` classes (`#onePass`, `#unsimplified`, `#partlySimplified`, `#plainFrame`, `#unspecialized`, `#sharedRc`, `#outgrown`, `#calledExternal`, `#boundsDynamic`, `#simdDeclined`, `#fusionDeclined`) in deterministic sorted order so regressions fail CI via `--max-fallbacks` / `--strict` or appear inline as LSP inlay hints.
- **Deterministic Parallel UMP & Perceus RC Planning (`jobs=1 == jobs=N`):** Parallel RC liveness, insertion, verification, and release scheduling (`zed/selfhost/driver/par_pipeline/`, `zed/selfhost/ds/par_exec/`) produces bit-identical `RegionRcSummary` tables and SHA-256 ELF binaries across `ZED_COMPILE_JOBS=1` and `ZED_COMPILE_JOBS=N`.

---

## 5. Stack Management & Virtual-Thread Stack Preservation

Heap elimination and exact Perceus reclamation solve heap overhead, but deep recursion and high-fanout concurrency also demand principled **call-stack management**. Zed uses a **three-tier stack architecture** whose policy dispatch is **partially evaluated and tree-shaken at compile time**—guaranteeing zero overhead on platforms with 64-bit virtual memory while supporting unbounded dynamic stacks and carrier-detached virtual threads everywhere.

### 5.1 Compile-Time Policy Selection & Zero-Overhead Tree-Shaking

Zed never branches at runtime between lazy virtual stacks and dynamically copied stacks. The target profile selects the active stack policy as a compile-time constant, and partial evaluation plus dead-code elimination tree-shake out every unused mechanism:

- On 64-bit OS targets supporting lazy virtual stacks, **zero** prologue stack-limit checks, **zero** stack-copy/shrink helpers, and **zero** stack-map metadata tables are emitted into synchronous native code (`0.0%` per-call overhead, audited via `objdump`/`nm`).
- Only platforms without large virtual address overcommit (`wasm32`, 32-bit/no-MMU targets) and call graphs that explicitly suspend arbitrary-depth virtual threads emit the contiguous copying-stack machinery.

```mermaid
%%{init: {'flowchart': {'wrappingWidth': 420, 'padding': 16, 'nodeSpacing': 32, 'rankSpacing': 40}}}%%
flowchart TD
    A["`**Function Call / Task Execution**`"] --> B{"`**Tail Call?**`"}
    B -- "Yes (All Targets)" --> C["`**Tier 1: Guaranteed TCO**
    Lowered to loop / jmp (O(1) stack, Perceus drops sequenced before transfer)`"]
    B -- "No (Compile-Time PE Dispatch)" --> D{"`**64-Bit Lazy VA Target?**
    Linux / macOS / Windows (x64, ARM64, RV64)`"}
    D -- "Yes (Native / Carrier)" --> E["`**Tier 2: Lazy Virtual Stack**
    MAP&#95;NORESERVE / MEM&#95;RESERVE (0.0% per-call hit)
    4 KiB demand paging + MADV&#95;DONTNEED tail reclaim
    PROT&#95;NONE guard page + sigaltstack → exit 3`"]
    D -- "No (wasm32, 32-bit / No-MMU)<br/>or Parked Virtual Thread" --> F["`**Tier 3: Contiguous Copying Stack**
    Zero user &amp;local ptrs → compact compiler stack maps
    2× grow on overflow; ½× shrink when live ≤ 1/8 cap
    System-stack switch across @foreign C FFI`"]
```

### 5.2 Guaranteed Tail-Call Optimization (All Platforms)

On every target backend (`x86_64`, `aarch64`, `riscv64`, `wasm32`/`wasm64`), Zed guarantees **Tail-Call Optimization (TCO)** for both self-recursive and mutually recursive tail calls. Perceus sequences all dead-value `#drop` and `#tryReuse` operations strictly *before* the tail transfer, allowing tail calls to lower directly to in-place register moves and jumps (`jmp` / `b`) with strictly $O(1)$ stack space and zero frame allocation.

### 5.3 Lazy 64-Bit Virtual Stack Reservations (`0.0%` Per-Call Overhead)

On 64-bit operating systems with demand-paged virtual memory (Linux, macOS, and Windows across `x86_64`, `aarch64`, and `riscv64`), Zed reserves large configurable virtual stacks (`ZED_STACK_SIZE`, defaulting to `128–256 MiB`) for main and OS carrier threads using native OS virtual memory primitives:

- **Zero Upfront Physical Commit:** Linux and macOS reserve stacks via `mmap(MAP_ANONYMOUS | MAP_PRIVATE | MAP_NORESERVE)` (and Mach-O `-stack_size`); Windows uses `MEM_RESERVE` with a sliding `PAGE_GUARD` page (`/STACK`). Physical RAM is committed strictly 4 KiB at a time on first page touch, so programs with modest call depths consume zero additional resident RAM while supporting 16×–32× deeper non-tail recursion than standard 8 MiB OS stacks without requiring users to raise `ulimit -s`.
- **Mandatory Guard-Page Probing & Post-Link `@stack` SCC Certification:** Any frame of at least one page (`>= 4 KiB`) emits deterministic per-page stack probing (`__chkstk` on Windows, inline probe loops on Linux/macOS/ARM64/RV64) so a large frame can never skip past the guard page into adjacent mappings. For static stack budgets (`@stack(bytes: N)`), `zed/backend/link/stack_and_frames/` proves exact worst-case linked byte stack depth via Lean-checked post-link SCC analysis across direct, indirect/closure, and `TerminationCert`-bounded call graphs.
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

## 6. Zero-Trust Certification, Formal Proofs, Verification & Instrumentation (`UMP-6A/B/C`)

Every memory and fusion transformation is **strictly fail-closed** behind four independent defense layers:

### 6.1 Tiny-TCB Linear-Time Certificate Verifiers (`zed/selfhost/verify/`)

Zed's isolated verification modules have **zero dependency** on `opt/`, `stage/`, or `codegen/`. They independently re-verify framed BLAKE3 certificates (`MEMORY_PLAN_HASH_TAG = "zed.zir.memory_plan.v1"`, `CARRIER_CODEC_CERT_TAG = "zed.verify.carrier_codec_fuse.v1"`) in $O(V + E)$ linear time, returning `Grade::Proved` only when every invariant holds:

- `verify/memory_plan_check.zed` (`build_memory_plan_cert`, `verify_memory_plan_cert`): linear ownership credit `1`, absence of unguarded `Dup`, `Gamma`/`Theta` join soundness, and non-escaping `StackLocal`/`RegionArena` bounds.
- `verify/rc_spec_check.zed`: structural clone isomorphism, call-site ownership seeding, and inductive invariance of every `UMP-2` clone.
- `verify/interproc_sroa_check.zed`, `verify/sroa_check*.zed`: inter-procedural parameter and multi-branch return SROA field flattening certificates.
- `verify/carrier_codec_cert*.zed`: Law `M5`/`M6` multi-carrier and multi-stage codec fusion, strict non-escape, left-to-right fallible error order (`ElseHandle`), `@fuel`, and `@cryptosafe` isolation.

### 6.2 Machine-Checked Lean 4 Proofs (`lean --trust=0`)

`verify/lean/ZedVerify.lean` (`lean --trust=0 -DwarningAsError=true`, `0` `sorry`, `0` custom axioms, gated by `zedc kernel-gate` with 28 bypass patterns & 14 tamper self-tests; see [Verification](Verification)) formally verifies:

- **`UnifiedMemoryPlan` / `Part2` / `Part3`:** `StaticCard` semilattice laws (`join_comm`, `join_assoc`, `join_idem`), non-forgery (`unique_not_forged_from_dynamic`, `borrowed_forbids_mutation`), elision soundness (`unique_{cow,drop,reuse}_elision_eq`, `knownShared_drop_preserves_live`), polyvariant specialization, Laws `M1`–`M4`, `RegionArena` bulk-drop isolation, and poisoned-heap oracle soundness.
- **Beyond-Perceus & Low-Level Soundness Modules:** `PerceusNoAliasStaticReuseSound.lean`, `BeyondPerceusSound.lean`, `BorrowedInteriorPtrRcSound.lean`, `DominatedBorrowSliceSound.lean`, `InPlaceContractFipSound.lean`, `Ump8CarrierCodecFuse.lean`, `OutcomeDisjointRestitution`, `W107AutoSwapOutRc1Sound`, `W107ZeroCopyBorrowedFfiSound`, `W107PackedF32Neon4sAvx2Sound`, `W107MonoGenericsUnboxedStructSound`, Rideau–Leroy `regalloc_verify`, post-link `@stack` SCC certification, and `ZABI v1` shared `ZedRtContext` RC conservation.

### 6.3 Runtime Oracles, `--valgrind-slab`, Chaos VOPR & SMT Fuzzing

1. **Exact Live-Object Accounting (`ZED_S1_VERIFY_LIVE_ZERO=1`):** Every mortal slab/page-pool allocation increments `g_s1_live_objects` at `__rt_state_base()`; clean process exit drains internal runtime caches (`slab_inv_cache_release_all`, `slab_nf_release_all`, `slab_cc_release_all`, `slab_pool_drain`) and asserts `g_s1_live_objects == 0`.
2. **Strict Runtime Integrity & Poisoned-Heap Uniqueness Oracle (`ZED_RT_STRICT=1`, `ZED_RT_ASSERT_UNIQUE=1`):** `ZED_RT_STRICT=1` audits `Z13_HDR_MAGIC`, UAF, double-free, and overlapping `S1Arr` flags; `ZED_RT_ASSERT_UNIQUE=1` (`ssa_ump_elide.zed`) dynamically checks `rc == 1 && !atomic` at every elided `Unique` site, deterministically tripping on any aliased or atomically promoted object.
3. **Opt-In `--valgrind-slab` Memcheck & DWARF-5 (`-g`):** Default release builds (`SLAB_HOOKS_ENABLED = 0`) emit **zero** Valgrind symbols, magic-NOP bytes, or redzone overhead (`0%` overhead). Opt-in `--valgrind-slab` builds `libzed_rt_pure_valgrind.a` with 16-byte leading/trailing `NOACCESS` redzones and pure-Zed Memcheck client requests (`s1_vg_client_req_elf.zed`), paired with `-g` DWARF-5 line info for `0 errors / 0 leaks` Valgrind Memcheck, Callgrind, and Massif auditing.
4. **Adversarial SMT Concolic, Forgery & VOPR Fault Fuzzing (`zedc sim`, `ump_smt_fuzz_test.zed`):** Synthesizes 2-adic `QF_BV`/`QF_LIA` key-collision counterexamples verifying Laws `M1`/`M2a`/`M3`, compares 4-way differential parity (`zed-kernel == Pre-UMP JIT == Post-UMP JIT == Stripped AOT ELF`) with `live_objects == 0`, tests 100% fail-closed certificate forgery rejection, and runs deterministic VOPR fault-injection campaigns asserting `live_objects == 0 && open_resources == 0`.
5. **Strict Non-Interference Isolation:** `@cryptosafe` (DOIT/DIT/`Zkt` constant-time zeroization prior to free), `@fuel(n)` exact accounting, `@memoized` cache boundaries, cross-thread `SharePlan` (`RC_ATOMIC_BIT`), and stack-resident synthetic RC slots (`REFCOUNT_FRAME = -1`, `STACK_UNIQ_RC`) are strictly excluded from non-atomic `Unique` elision or heap `free` paths.

```bash
# Run a compiled pure-Zed binary with exact zero-leak, strict header, and poisoned-uniqueness auditing:
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ZED_RT_ASSERT_UNIQUE=1 ./my_app

# Audit with Valgrind Memcheck (with DWARF-5 line info via -g):
zedc build -g my_app.zed -o my_app
valgrind --leak-check=full --error-exitcode=99 ./my_app
```

### 6.4 Pure-Zed Architecture & Implementation Map

| Phase | Spec Section | Pure-Zed Implementation (`zed/selfhost/` & `zed/prelude/`) | Verifier & Lean 4 Proof |
| --- | --- | --- | --- |
| **UMP-1A** | §4.1 | `zir/memory_plan{,_eval,_ctrl,_ops,_rc,_arena}.zed` | `verify/memory_plan_check.zed`, `UnifiedMemoryPlan` |
| **UMP-1B / Shims** | §4.3 | `codegen/rt_ump_fast.zed`, `codegen/ssa_ump_elide.zed`, `prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed` | `UnifiedMemoryPlan` (`unique_*_elision_eq`), poisoned-heap oracle |
| **UMP-2** | §4.2 | `opt/rc_specialize/{region_borrow,card1_elision,...}.zed` | `verify/rc_spec_check.zed`, `polyvariant_spec_preserves_eval` |
| **UMP-3A / 3B** | §3.3 | `opt/{interproc_sroa/,loop_record_sroa.zed,certify_inline_sroa.zed}`, `stage1_driver/ir_opt_{bump_arena,stack_local_arr,tier23_driver}.zed` | `verify/{interproc_sroa_check,sroa_check*}.zed`, `region_arena_bulk_drop_preserves_external` |
| **UMP-4 / 5** | §3.1–§3.2 | `opt/{cross_fn_fuse,sm_fuse,fuse,hoist}/`, `stage1_driver/ir_opt_{stream_fuse,v7_deforest}.zed` | `UnifiedMemoryPlan` (`M1`/`M2a`/`M3`), `UnifiedMemoryPlanPart2` (`M2b`/`M2c`/`M4`) |
| **UMP-6 / 7** | §5 | `tests/ump_smt_fuzz_*.zed`, `verify/lean/ZedVerify.lean`, `ZedPL/zed-benchmarks` | Zero-trust Lean 4 (`--trust=0`, `0` `sorry`) + Core-0 PMU + 4-way differential parity |
| **UMP-8** | §3.4 | `opt/{carrier_fuse,codec_fuse,stream_bridge}/` | `verify/carrier_codec_cert*.zed` (`Grade::Proved`), `Ump8CarrierCodecFuse.lean` |
| **Stack Tiers 1–3** | §5 | `prelude/rt_exports_s1_abi/s1_abi_stack_guard.zed`, `backend/link/stack_and_frames/`, PE target stack dispatch | `test_item114_stack_overflow_exit3_rtg.sh`, post-link `@stack` SCC certification |

---

## 7. Comparative Summary

| Dimension | Zed (Extended Perceus + UMP) | Rust (Borrow Checker) | Go / Java / JS (Tracing GC) | C / C++ (Manual / RAII) | Swift / Python (Standard RC) |
| --- | --- | --- | --- | --- | --- |
| **Memory Safety** | Guaranteed spatial + temporal safety; zero cycles by construction (`HeapDAG`) | Guaranteed in safe Rust; `unsafe` escape hatch | Guaranteed spatial + temporal safety | Unchecked (`malloc`/`free`, UAF, double-free, OOB) | Safe, but requires `weak`/`unowned` or cycle GC |
| **Deallocation Timing** | **Exact last use** (mid-expression / branch entry; immediate `#tryReuse`) | Lexical scope exit (`Drop` at `}` unless moved) | Nondeterministic (deferred to GC cycle) | Manual `free()` or lexical scope exit (C++ RAII) | Lexical scope exit / end of statement (plus cycle GC in Python) |
| **GC Pause Times** | **None** (`0 ms`) | **None** (`0 ms`) | Stop-the-world / concurrent tracing pauses & write barriers | **None** (`0 ms`) | None (Swift) or cycle-collector pauses (Python) |
| **Lifetime / Ownership Friction** | **None** (value semantics; opt-in `@inPlace` only where desired) | Lifetime annotations (`'a`), borrow-checker & interior mutability (`RefCell`) | **None** | Manual ownership discipline | Weak-reference dance to break retain cycles |
| **Allocator & Runtime** | Pure-Zed slab (`16..1024 B`) + power-of-2 page pool over raw `mmap`/`munmap`; **zero `libc`** | System `malloc`/`free` (or custom global allocator) | Managed GC heap & runtime | `libc` `malloc`/`free` / `new`/`delete` | System `malloc`/`free` / pymalloc |
| **RC / Boxing Overhead** | Compiled away via UMP (`StaticCard` elision, Laws `M1`–`M6` fusion, SROA, borrowed params/ADT/collections, packed/Hurwitz/`@dense`/14B SSO) | Zero RC (unless `Rc`/`Arc` used explicitly) | Per-object GC headers & tracing overhead | Zero RC (unless `std::shared_ptr`) | Frequent `retain`/`release` traffic (often atomic) |
| **In-Place Functional Mutation** | Automatic CoW (`RC == 1`), `#tryReuse`, `cs[c]*.method(...)` swap-out, polyvariant specialization, opt-in `@inPlace` | Explicit `&mut` in-place mutation | Allocates new values or mutates aliased references | Explicit pointer mutation | CoW on stdlib collections (Swift); mutable objects (Python) |
| **Stack Management & Recursion** | Compile-time PE 3-tier: guaranteed TCO (all targets) + 64-bit lazy virtual stacks (`0.0%` hit, `MADV_DONTNEED`, `sigaltstack` -> `exit 3`) + `2×`/`½×` (`<= 1/8`) copying fallback & compact parked virtual threads | Fixed OS stacks (2–8 MiB), no guaranteed TCO; opt-in `stacker` crate | Contiguous copying stacks (Go, ~1–3% prologue check) or fixed/GC stacks (Java/JS) | Fixed OS stacks (typically 1–8 MiB), raw `SIGSEGV` on overflow | Fixed OS stacks (Swift) or heap interpreter frames with fixed recursion limit (Python) |
| **Cross-Dylib Ownership** | Native **`ZABI v1`** (`ZedRtContextV1` preserves owned/borrowed/reuse) + `@borrowed` C-FFI | Unstable Rust ABI; falls back to C ABI (`extern "C"`) | C ABI / JNI / cgo marshaling | C ABI / platform C++ ABI | Swift ABI (Apple) / CPython C-API refcount discipline |

---

## Further Reading

- [`design/05-compilation-and-runtime/10-unified-memory-plan.md`](https://github.com/ZedPL/zedc/blob/main/design/05-compilation-and-runtime/10-unified-memory-plan.md) — Normative specification of the Unified Memory Plan, Laws `M1`–`M6`, and static Perceus partial evaluation.
- [`docs/ZERO_ALIAS_BEYOND_PERCEUS_SPEC.md`](https://github.com/ZedPL/zedc/blob/main/docs/ZERO_ALIAS_BEYOND_PERCEUS_SPEC.md) — Passes #1–#8, UMP cost tiers, and Lean 4 soundness proofs.
- [`design/05-compilation-and-runtime/01-zir-and-memory.md`](https://github.com/ZedPL/zedc/blob/main/design/05-compilation-and-runtime/01-zir-and-memory.md) — ZIR RVSDG architecture, Construction-Rank Acyclicity, and Perceus lowering.
- [`design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md`](https://github.com/ZedPL/zedc/blob/main/design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md) — Word-granularity `@dense [T]` ABI, guard-word proofs, and per-ISA lowering.
- [`docs/CORE_MINIMIZATION_STDLIB_PUSHDOWN.md`](https://github.com/ZedPL/zedc/blob/main/docs/CORE_MINIMIZATION_STDLIB_PUSHDOWN.md) & [`docs/TWO_AXIS_COMPILER_SPECIALIZATION.md`](https://github.com/ZedPL/zedc/blob/main/docs/TWO_AXIS_COMPILER_SPECIALIZATION.md) — Architectural blueprints powered by UMP & `S0` partial evaluation.
- [`docs/ZED_STYLE_GUIDE.md`](https://github.com/ZedPL/zedc/blob/main/docs/ZED_STYLE_GUIDE.md) — Idiomatic `.where`, `><`, `cs[c]*.method(...)`, `@unboxed`, `@dense`, and `@borrowed` patterns.
- [ZedPL Official Site](https://zedpl.org/) | [`ZedPL/zedc` Wiki](Home)
