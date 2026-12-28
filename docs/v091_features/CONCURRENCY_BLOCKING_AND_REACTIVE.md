# Zed `v0.9.1` Concurrency, Implicit Blocking Lattice, and Reactive Systems

This document specifies Zed `v0.9.1`'s colorless implicit-async execution model, 3-state `@nonblocking` / `f::blocking` verification lattice, deterministic work-stealing parallelism, multiplexed `EventLoop` / `LoopGroup` channels, glitch-free reactive waves, DBSP incremental `Stream(T)` pipelines, and CALM `LVar` join-semilattices in [`ZedPL/zedc`](https://github.com/ZedPL/zedc) and [`ZedPL/libzed`](https://github.com/ZedPL/libzed).

- **Website & Docs:** <https://zedpl.org/>
- **Wiki Quick-Start:** [Concurrency and Blocking](../wiki/Concurrency-and-Blocking.md)
- **Related `v0.9.1` Guides:** [Language & Syntax (`v0.9.1`)](./LANGUAGE_AND_SYNTAX_V091.md) | [Networking, Persistence, and `zedqlite`](./NET_PERSISTENCE_AND_ZEDQLITE.md)
- **Normative Specs:** [`design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md`](../../design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md) | [`design/03-core-calculus-and-semantics/07-event-loops-and-multiplexed-io.md`](../../design/03-core-calculus-and-semantics/07-event-loops-and-multiplexed-io.md) | [`design/03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md`](../../design/03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md) | [`design/05-compilation-and-runtime/05-runtime-and-parallelism.md`](../../design/05-compilation-and-runtime/05-runtime-and-parallelism.md)

## 1. Colorless Implicit Async & the 3-State Blocking Effect Lattice

Zed eliminates function coloring: there are **no** `async`, `await`, or `@blocking` keywords anywhere in the surface language (`design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md` §6.7). Every port operation suspends its region continuation threadlessly on `#block` (toggling `epoll`/`io_uring`/`kqueue`/IOCP interest without holding an OS thread), while the compiler statically tracks blocking capability through a monotone 3-state lattice (`zed/selfhost/check/order_facet/nonblocking.zed`).

```mermaid
flowchart LR
    NB["#nonblocking (Verified O(1) never-blocking on all live paths)"] --> ANB["#assumedNonblocking(foreign_name, span) (Trusted FFI @nonblocking)"]
    ANB --> BLK["#blocking(BlockingReason, span) (Port op, unannotated FFI, blocking release, or blocking callee)"]
```

### 1.1 Lattice Ordering & Propagation Rules

`zed/selfhost/check/order_facet/nonblocking.zed` defines `NonblockingStatus` and `nonblocking_join` with strict total ordering `#nonblocking < #assumedNonblocking < #blocking`:

1. **Ports default to `#blocking`:** Every port read, write, push, or stream operation and every unannotated `@foreign` declaration defaults to `#blocking` (`#blockingPortOp(p)` / `#unannotatedForeign(f)`). Writing `@blocking` is rejected as a surface diagnostic (`design/04-type-system-and-verification/07-diagnostics-and-repairs.md`).
2. **Opt-in `@nonblocking` (and `@stateless`):** Marking a Zed function `@nonblocking` (or `@stateless`, which implies `@nonblocking`) requires every live path in its call tree — including implicit last-use `with release(f)` destructors (`#blockingReleaseHandler(h)`) — to verify `#nonblocking`. Any reachable blocking callee (`#blockingCallee(c)`) emits `NonblockingViolation` with the full live `call_chain` witness (`e_nonblocking_violation`).
3. **FFI trust grading (`#assumedNonblocking`):** An `@foreign` declaration marked `@nonblocking` / `@stateless` is graded `#assumedNonblocking(foreign_name, span)`. Under strict verification mode (`--strict`), calling an assumed-nonblocking foreign symbol from a `@nonblocking` function triggers `e_nonblocking_assumed_strict`.
4. **Non-blocking port policies:** `expr_declares_nonblocking_port` verifies that a port used inside a `@nonblocking` function carries both `nonblocking` and a non-blocking overflow policy (`#full`, `#dropOldest`, or `#dropNewest` — never `#block`).
5. **Transitive `f::blocking` & conditional reachability:** Blocking status propagates transitively across call edges (`f::blocking`); dead/unreachable branches are excluded from live-path checks, while any live conditional branch calling a `#blocking` operation lifts the enclosing function's join to `#blocking` (preserving sound fail-closed verification across conditional boundaries).

### 1.2 LSP Hover & Inlay Exposure

The pure-Zed LSP handlers (`zed/tooling/lsp_handlers/hover_inlay.zed`, `zed/selfhost/lsp/doc_comment_symbol_links.zed`, and `zed/selfhost/lsp/doc_links_resolve.zed`) expose resolved types, physical units/bounds, active facets (`clean`, `exact`, `ieee`, `approx`, `cryptosafe`), reactive hoisting strata (`static`, `init_once`, `loop_inv`, `wave`), and failure-propagation inlay hints in `O(log N)` span lookup time, with byte-identical hover Markdown across source identifiers and intra-doc `[symbol]` links. In addition, `zed/tooling/agent_review/realtime_check.zed` audits real-time call graphs for `has_blocking_io`, `allocates_heap`, and `has_external_io` violations.

---

## 2. Deterministic Parallelism, Event Loops, and Structured `LoopGroup` Concurrency

Zed rejects shared-memory data races and ad-hoc mutexes/STM by construction: all values are immutable under Perceus RC, and concurrent execution is structured around deterministic parallel forks, multiplexed `EventLoop` reactors, and typed channels (`design/05-compilation-and-runtime/05-runtime-and-parallelism.md`, `design/03-core-calculus-and-semantics/07-event-loops-and-multiplexed-io.md`).

### 2.1 Work-Stealing `par` / `par_map`, Speculative `&&&`/`|||`, & Deterministic Wavefronts

- **Typed value-returning `par [e0, e1, ...]` and `par_map(xs, f)`:** Analyzed by `zed/selfhost/opt/par_fork_plan/value_{plan,purity}.zed` and lowered by `zed/selfhost/codegen/par_fork/{admit,par_map_lower,ssa_value_fork}.zed`. An iterative `O(V + E)` purity audit rejects impure or `@cryptosafe` forks (`ValueForkReject`: `#forbiddenUnderCryptosafe`, `#effectfulPortCall`, `#impureEdgeOrStateToken`, `#unprovedIndirectOrImpurePrim`, `#emptyOrTrivialInput`, `#serialOrHintedInline`, `#belowWorkQuantum`). Admitted forks promote shared outer captures to atomic Perceus RC (`zed_rt_promote_rc_atomic`), dispatch across `HeartbeatScheduler` (`zed_rt_par_fork_all`), and gather results in ascending slot order so 1-core and N-core runs are bit-identical with `live_objects() == 0`.
- **Cost-guarded fork admission (`libzed::sys::parallel`):** `choose_fork_mode(est_work_us, tau_fork_us, workers)` selects `#inline` below `tau_fork` (default `30 us`), `#guarded(threshold:)` in `[tau, 4 * tau)`, and `#always` above `4 * tau`; `partition_chunks(total_items, workers)` yields contiguous `ChunkSpan` slices differing by at most `1`.
- **Temporal short-circuiting (`&&&` / `|||`):** Evaluates sibling branches concurrently with a `CancelGroup`; the first absorbing Boolean (`false` for `&&&`, `true` for `|||`, or a bubbling failure atom) atomically wins (`compare_exchange(PENDING -> WON, AcqRel)`), cancels siblings at their next heartbeat safepoint, and joins with `live_objects() == 0`.
- **BFGS reservations & 2D tiled wavefronts:** Irregular graph updates use Blelloch-Fineman-Gibbons-Shun deterministic reservations, and 2D DP recurrences parallelize via tiled anti-diagonal wavefronts bounded by `ZED_THREADS` (minimum work quantum `>= 65,536` cells, serial fallback below threshold).
- **Single-thread cooperative execution:** On single-core, `--no-threads`, `#wasm`, or `#mcu` targets, `SerialScheduler` executes cooperatively on one thread with zero atomic RC overhead (`TargetSpec` automatic single-thread RC specialization).

### 2.2 Multiplexed `EventLoop`, Bounded `Channel` / `BiChannel`, and `LoopGroup`

Rather than unstructured `spawn` threads or mutable locks, I/O-bound concurrency uses `libzed::sys::event_loop` (`src/sys/event_loop/facade.zed`, `design/03-core-calculus-and-semantics/07-event-loops-and-multiplexed-io.md`):

| Primitive | Mechanism & Compile-Time Guarantee |
| --- | --- |
| `WaitMode` (`#registered(#level \| #edge)`, `#poll(interval:)`, `#blocking(workers:, readTimeout:)`) | OS multiplexing via `io_uring`/`epoll` (Linux), `kqueue`/`FSEvents` (macOS), IOCP (Windows), WASI `poll_oneoff`. Blocking sources attached as `#registered` fail closed (`E_EVENT_LOOP_BLOCKING_SOURCE_NEEDS_MODE`); `#blocking(workers:)` fails on `--no-threads`/`wasm32` (`E_EVENT_LOOP_BLOCKING_REQUIRES_THREADS`). |
| Chronological arrival ordering | Ready source queues merge via an `O(log S)` binary min-heap keyed by `(stamp.at, stamp.seq)`. |
| Threadless backpressure | Bounded per-source queues (`DEFAULT_HIGH_WATER = 4_096`, `DEFAULT_LOW_WATER = 2_048`, `DEFAULT_MAX_BYTES = 16 MiB`, global cap `65_536` events / `256 MiB`) disarm OS ingress (`EPOLLIN` off) under `#block` with zero blocked threads. |
| `Channel` / `BiChannel` & `LoopGroup` | Every channel read end is a `Stream(T)`; `LoopAction.#send(tx, msg)` is loop-integrated non-blocking. Static `S0` topology analysis rejects synchronous `sendBlocking` on any cycle with `E_EVENT_LOOP_CHANNEL_DEADLOCK_CYCLE`. |

```mermaid
flowchart TD
    S1["TCP/Unix Socket (#registered)"] --> H["O(log S) Min-Heap Merge (stamp.at, stamp.seq)"]
    S2["Timer Wheel (CLOCK_MONOTONIC)"] --> H
    S3["Blocking FFI Pool (#blocking workers: 1..256)"] --> H
    H --> R["EventLoop Reactor Tick"]
    R -->|"LoopAction.#send (non-blocking)"| CH["Bounded Channel / BiChannel"]
    CH -->|"Backpressure at highWater"| BP["Disarm OS Ingress (EPOLLIN off, 0 blocked threads)"]
```

*(Note: Zed does not expose user-level `atomic` STM blocks, `with lock` mutexes, `with scope` thread spawners, or stackless `yield` coroutine keywords; cooperative suspension is handled implicitly at port/stream boundaries and structured concurrency is modeled via `par`/`par_map`, `EventLoop`, and `LoopGroup`.)*

---

## 3. Glitch-Free Reactive Waves, DBSP `Stream(T)`, and CALM `LVar`s

### 3.1 Glitch-Free Reactive Waves & 5-Tier Variability Staging

Incoming port events commit into discrete waves with monotonic timestamp `t` (`design/05-compilation-and-runtime/05-runtime-and-parallelism.md` §5, `design/05-compilation-and-runtime/07-reactivity-and-staging-theory.md`):

- The runtime marks the reverse-dependency dirty cone, schedules dirty nodes in topological order (placing CALM barriers strictly at non-monotone operators), and publishes updated outputs atomically — guaranteeing **strict glitch freedom** (no observer sees half-updated derived state).
- Five-tier variability staging (`ChangeStratum`) automatically classifies expressions across constant folding, compile-time partial evaluation (`mix`), `InitOnce`/LICM hoisting, selective `@reactive` / `@memoized` Adapton early-cutoff memoization, and uncached hot recomputation.

### 3.2 DBSP Incremental `Stream(T)` Engine

`Stream(T)` pipelines execute identically over finite collections and live event streams (`incremental == batch` equivalence; `design/03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md`):

- **Signed Z-set deltas (`ZBatch<K, V>`):** Persistent PAM-tree multisets with `i64` weights and static `distinct` elision.
- **Core ZIR operators:** First-class shared `Arrangement` indexes, `Diff`, `Integrate`, `Delay(k)` ($z^{-k}$ mapped to generations), `EnterScope` / `LeaveScope`, one-sided `StreamJoin` / `StreamSemijoin`, linear `k`-way `AltNeu` delta joins, and nested-stream incremental `fix`.
- **Event-time windows & watermarks:** `.window(width:, time:, lateness:, late: #drop)` closes windows deterministically by event-time watermarks; `.merge` and `.latest` compose streams with Naiad compile-time path-summary cycle verification.
- **Long-lived multi-output plans:** `DbspPlanHandle` supports atomic two-phase `prepare` / `commit` / `rollback` steps and canonical-tree float reductions that stay bit-identical to batch evaluation.

### 3.3 CALM Monotone `LVar`s & Bounded Join-Semilattices

`zed/lib/lattices/calm_lattices.zed` provides five pure-Zed (`PortCaps = []`) finite-height join-semilattices (`MaxIntLattice`, `MinIntLattice`, `BoolOrLattice`, `SetUnionLattice`, `MapUnionLattice`) with explicit overflow `#top` states, `HeightWitness` ascending-chain termination proofs, monotone `LVar` cells (`put`/`join`, freeze barriers, `ThresholdRead = LatticeVal | #notYetFinal | #latticeMismatch`), and quorum commitment-lane state (`QuorumState`, `QuorumCommitResult = #approved(QuorumSigner) | #rejected(QuorumSigner) | #notYetFinal`):

```zed
PortCaps = [];

import lattices.calm_lattices.{
    LVar,
    MaxIntLattice,
    SetUnionLattice,
    QuorumState,
    ThresholdRead,
};

/// Demonstrates a bounded MaxIntLattice join without coordination barriers (CALM monotone).
max_join(a: MaxIntLattice, b: MaxIntLattice) -> MaxIntLattice = MaxIntLattice(
    val: if a.val >= b.val then a.val else b.val,
    min_val: a.min_val,
    max_val: a.max_val,
);

/// Aggregates a sequence of monotonic readings into a single bounded lattice value.
fold_readings(xs: [int], lo: int, hi: int) -> MaxIntLattice = loop i {
    initial .acc = MaxIntLattice(val: lo, min_val: lo, max_val: hi);
    while i < xs.len;
    raw = xs[i] else #outOfBounds -> @sentinel lo;
    clamped = if raw < lo then lo else if raw > hi then hi else raw;
    .acc' = max_join(.acc, MaxIntLattice(val: clamped, min_val: lo, max_val: hi));
}.acc;
```
