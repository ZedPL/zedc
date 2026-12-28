# Zed Concurrency, Implicit Blocking Lattice, M:N Park-on-Block, Actors/Channels, and Reactive Systems

This document specifies Zed's colorless implicit-async execution model, 3-state `@nonblocking` / `f::blocking` verification lattice and LSP/real-time indicators, M:N park-on-block work-stealing scheduler + OS reactor integration, built-in cooperative `spawn` tasks, stateful actors, and bounded/unbounded MPMC channels, lock-free `SyncRefHandle` / `CancelGroup` structured concurrency, multiplexed `EventLoop` / `LoopGroup` reactors, glitch-free reactive waves, DBSP incremental `Stream(T)` pipelines, and CALM `LVar` join-semilattices in [`ZedPL/zedc`](https://github.com/ZedPL/zedc) and [`ZedPL/libzed`](https://github.com/ZedPL/libzed).

- **Website & Docs:** <https://zedpl.org/>
- **Wiki Quick-Start:** [Concurrency and Blocking](../wiki/Concurrency-and-Blocking.md)
- **Related Guides:** [M:N Park-on-Block Scheduler Design](./MN_PARK_SCHEDULER_DESIGN.md) | [Language & Syntax](./LANGUAGE_AND_SYNTAX_V091.md) | [Networking, Pure-Zed DNS, and `zedqlite`](./NET_PERSISTENCE_AND_ZEDQLITE.md)
- **Normative Specs:** [`design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md`](../../design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md) | [`design/03-core-calculus-and-semantics/07-event-loops-and-multiplexed-io.md`](../../design/03-core-calculus-and-semantics/07-event-loops-and-multiplexed-io.md) | [`design/03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md`](../../design/03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md) | [`design/05-compilation-and-runtime/05-runtime-and-parallelism.md`](../../design/05-compilation-and-runtime/05-runtime-and-parallelism.md)

## 1. Colorless Implicit Async & the 3-State Blocking Effect Lattice

Zed eliminates function coloring: there are **no** `async`, `await`, or `@blocking` keywords anywhere in the surface language (`design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md` §6.7). Every port operation defaults to blocking and suspends its continuation threadlessly on `#block` (M:N park-on-block carrier reuse across OS reactors without pinning an OS thread), while the compiler statically verifies `O(1)` opt-in `@nonblocking` guarantees through a monotone 3-state lattice (`zed/selfhost/check/order_facet/nonblocking.zed`).

```mermaid
flowchart LR
    NB["#nonblocking (Statically verified O(1) never-blocking on all live paths)"] --> ANB["#assumedNonblocking(foreign_name, span) (Trusted FFI @nonblocking; rejected under --strict)"]
    ANB --> BLK["#blocking(BlockingReason, span) (Port op, unannotated FFI, blocking release, or blocking callee)"]
```

### 1.1 Lattice Ordering & Propagation Rules

`zed/selfhost/check/order_facet/nonblocking.zed` defines `NonblockingStatus` and `nonblocking_join` with strict total order `#nonblocking < #assumedNonblocking < #blocking`:

1. **Ports default to `#blocking`:** Every port read, write, push, or stream operation and every unannotated `@foreign` declaration defaults to `#blocking` (`#blockingPortOp(p)` / `#unannotatedForeign(f)`). Writing `@blocking` is rejected as a surface diagnostic (`design/04-type-system-and-verification/07-diagnostics-and-repairs.md`).
2. **Opt-in `@nonblocking` (and `@stateless`):** Marking a Zed function `@nonblocking` (or `@stateless`, which implies `@nonblocking`) requires every live path in its call tree — including implicit last-use `with release(f)` destructors (`#blockingReleaseHandler(h)`) — to verify `#nonblocking`. Any reachable blocking callee (`#blockingCallee(c)`) emits `NonblockingViolation` with the full live `call_chain` witness (`e_nonblocking_violation`).
3. **FFI trust grading (`#assumedNonblocking`):** An `@foreign` declaration marked `@nonblocking` / `@stateless` is graded `#assumedNonblocking(foreign_name, span)`. Under strict verification mode (`--strict`), calling an assumed-nonblocking foreign symbol from a `@nonblocking` function triggers `e_nonblocking_assumed_strict`.
4. **Non-blocking port policies:** `check_nonblocking_port_policy` verifies that any port used inside a `@nonblocking` function carries both `nonblocking` and a non-blocking overflow policy (`#full`, `#dropOldest`, or `#dropNewest` — never `#block`).
5. **Transitive `f::blocking` & conditional reachability:** Blocking status propagates transitively across call edges (`f::blocking`); dead/unreachable branches are excluded from live-path checks, while any live conditional branch calling a `#blocking` operation lifts the enclosing function's join to `#blocking` (preserving sound fail-closed verification across conditional boundaries).

### 1.2 Interprocedural Propagation, Zero-Overhead Lowering, & LSP Indicators

Interprocedural blocking propagation (`zed/selfhost/stage1_driver/static_blocking_prop.zed`, `static_blocking_prop_scan.zed`) computes the monotone fixpoint over `#nonBlocking < #mayBlock < #blocking` across all call trees (including mutual recursion), records concise witness chains (`fn A -> (conditional) fn B -> port read p`), rejects `@nonblocking` on any function reaching blocking ops or unbounded loops, and feeds directly into `zed/selfhost/stage1_driver/lower_park_yield.zed` (eliding `100%` of scheduler park checks and symbol imports on `#nonBlocking` functions) and LSP blocking badges (`zed/selfhost/bins/zedc_host/host_lsp_blocking.zed`). The pure-Zed LSP handlers (`zed/tooling/lsp_handlers/hover_inlay.zed`, `zed/selfhost/lsp/doc_comment_symbol_links.zed`, and `zed/selfhost/lsp/doc_links_resolve.zed`) also expose resolved types, physical units/bounds, active facets (`clean`, `exact`, `ieee`, `approx`, `cryptosafe`), reactive hoisting strata (`static`, `init_once`, `loop_inv`, `wave`), and failure-propagation inlay hints in `O(log N)` span lookup time (`SpanFactIndex`, `HoverResponse`, `InlayBatch`), while `zed/tooling/agent_review/realtime_check.zed` audits real-time call graphs for `has_blocking_io`, `allocates_heap`, and `has_external_io`.

---

## 2. M:N Park-on-Block Work-Stealing Scheduler, OS Reactors, & Deterministic Parallelism

### 2.1 M:N Park-on-Block Carrier Reuse & OS Reactor Integration

When a green task waits on `#block` (an incoming/outgoing socket op, a full bounded buffer, a timer, or an empty stream), the pure-RT scheduler (`zed/prelude/rt_exports_s1_gap/s1_gap_sched_park.zed`, `s1_gap_sched_reactor.zed`; see [`MN_PARK_SCHEDULER_DESIGN.md`](./MN_PARK_SCHEDULER_DESIGN.md)) **never** pins a 1:1 OS thread per blocked task (`design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md` §6.9, `design/03-core-calculus-and-semantics/07-event-loops-and-multiplexed-io.md`, `design/05-compilation-and-runtime/05-runtime-and-parallelism.md`):

- Each green task carries a 128-byte descriptor (`RUNNABLE`, `RUNNING`, `PARKING`, `PARKED`, `CANCELLED`, `DONE`) with a lost-wakeup-free atomic unpark permit (`__rt_atomic_add_u64`), Chase-Lev work-stealing carrier deques (`1..16` carriers + overflow ring), intrusive zero-pinning wait queues for channels/locks, and a bounded blocking FFI offload queue (`s1_ffi_offload_submit`).
- The parked continuation arms/disarms readiness interest on the target OS reactor:
  - **Linux:** `io_uring` / `epoll` (`epoll_create1`/`epoll_ctl`/`epoll_wait` via raw `__rt_syscall6`; `EPOLLIN` disarmed under high-water backpressure)
  - **macOS:** `kqueue` (`EVFILT_READ` / `EVFILT_VNODE` / `EVFILT_PROC` / `EVFILT_SIGNAL`)
  - **Windows:** IOCP / Winsock2 `WSAPoll` (`os_net_windows.zed`)
  - **WASI:** `poll_oneoff` (`wasi_snapshot_preview1`) / `wasi:io/poll@0.2.0` (`os_net_wasi.zed`)
- Every task completion and cancellation unconditionally drops its Perceus RC environment (`drop_task_env` -> `live_objects() == 0`). On single-core, `--no-threads`, `#wasm`, or `#mcu` targets, `S0` partial evaluation collapses the scheduler to cooperative single-thread `SerialScheduler` with **`0 B`** thread-pool overhead and non-atomic Perceus RC.

### 2.2 Work-Stealing `par` / `par_map`, Speculative `&&&`/`|||`, & Deterministic Wavefronts

- **Typed value-returning `par [e0, e1, ...]` and `par_map(xs, f)`:** Analyzed by `zed/selfhost/opt/par_fork_plan/value_{plan,purity}.zed` and lowered by `zed/selfhost/codegen/par_fork/{admit,par_map_lower,ssa_value_fork}.zed`. An iterative `O(V + E)` purity audit rejects impure or `@cryptosafe` forks (`ValueForkReject`: `#forbiddenUnderCryptosafe`, `#effectfulPortCall`, `#impureEdgeOrStateToken`, `#unprovedIndirectOrImpurePrim`, `#emptyOrTrivialInput`, `#serialOrHintedInline`, `#belowWorkQuantum`). Admitted forks promote shared outer captures to atomic Perceus RC (`zed_rt_promote_rc_atomic`), dispatch across `HeartbeatScheduler` (`zed_rt_par_fork_all`), and gather results in ascending slot order so 1-core and N-core runs are bit-identical with `live_objects() == 0`.
- **Cost-guarded fork admission (`libzed::sys::parallel`):** `choose_fork_mode(est_work_us, tau_fork_us, workers)` selects `#inline` below `tau_fork` (default `30 us`), `#guarded(threshold:)` in `[tau, 4 * tau)`, and `#always` above `4 * tau`; `partition_chunks(total_items, workers)` yields contiguous `ChunkSpan` slices differing by at most `1`.
- **Temporal short-circuiting (`&&&` / `|||`):** Evaluates sibling branches concurrently under a `CancelGroup`; the first absorbing Boolean (`false` for `&&&`, `true` for `|||`, or a bubbling failure atom) atomically wins (`compare_exchange(PENDING -> WON, AcqRel)`), cancels siblings at their next heartbeat safepoint, and joins with `live_objects() == 0`.
- **BFGS reservations & 2D tiled wavefronts:** Irregular graph updates use Blelloch-Fineman-Gibbons-Shun deterministic reservations, and 2D DP recurrences parallelize via tiled anti-diagonal wavefronts bounded by `ZED_THREADS` (minimum work quantum `>= 65,536` cells, serial fallback below threshold).

---

## 3. Actors, Cooperative `spawn` Tasks, & Typed Bounded/Unbounded MPMC Channels

Zed ships built-in pure-RT cooperative `spawn` tasks, stateful actors with MPMC mailboxes, and typed bounded/unbounded MPMC channels (`zed/selfhost/stage1_driver/lower_actors_chan.zed` and `zed/prelude/rt_exports_s1_gap/s1_gap_actor_chan.zed` — 24 surface builtins lowered to 19 `@export_c` symbols with ticket-locked ring buffers, static Perceus RC ownership handoff via `actor_chan_rc_kind`, zero C shims, zero libc, and `0` leaks verified by `w213_14_actors_chan_rtg_tests.zed`):

| Group | Surface Builtins | Pure-RT `@export_c` Symbols | Return / Perceus RC Semantics |
| --- | --- | --- | --- |
| **MPMC Channels** | `chanNew([cap])`, `chanBounded(cap)`, `chanUnbounded()` | `s1_chan_new` | Allocates bounded (`cap > 0`) or unbounded (`cap == 0`) ticket-locked MPMC ring buffer |
| **MPMC Send / Recv** | `send(ch, v)` / `chanSend`, `recv(ch)` / `chanRecv`, `tryRecv(ch)` / `chanTryRecv` | `s1_chan_send`, `s1_chan_recv`, `s1_chan_try_recv` | `send` returns `#ok \| #full \| #closed` (retains RC on `#ok` only); `recv`/`tryRecv` return `T \| #empty \| #closed` transferring RC ownership directly |
| **Channel Lifecycle** | `chanLen(ch)`, `chanCap(ch)`, `chanIsClosed(ch)`, `chanClose(ch)`, `chanDrop(ch)` | `s1_chan_len`, `s1_chan_cap`, `s1_chan_is_closed`, `s1_chan_close`, `s1_chan_drop` | `chanClose` rejects new sends while allowing drain; `chanDrop` drains and drops all unread RC slots (`0` leaks) |
| **Cooperative Tasks** | `spawn(() -> expr)`, `taskJoin(t)`, `taskIsDone(t)`, `taskDrop(t)` | `s1_spawn_task`, `s1_task_join`, `s1_task_is_done`, `s1_task_drop` | `taskJoin` returns `T \| #closed` transferring RC result; `taskDrop` releases unconsumed RC result cleanly |
| **Stateful Actors** | `actorSpawn(init, (st, msg) -> st2 [, cap])`, `actorSend(a, msg)`, `actorStep(a)`, `actorDrain(a)`, `actorState(a)`, `actorStop(a)` | `s1_actor_spawn`, `s1_actor_send`, `s1_actor_step`, `s1_actor_drain`, `s1_actor_state`, `s1_actor_stop` | Owns state + handler closure + MPMC mailbox; `actorSend` returns `#ok \| #full \| #closed \| #stopped`; `actorStop` drops unread messages + handler and transfers final state (`State \| #stopped`) |

<pre><code>PortCaps = [];

<i>/// Producer-consumer MPMC channel + cooperative spawn task + stateful actor with zero Perceus leaks.</i>
actor_and_channel_demo() -&gt; <b>bool</b> {
    ch = chanBounded(4);
    t = spawn(() -&gt; {
        _s1 = send(ch, "alpha");
        _s2 = send(ch, "beta");
        "done"
    });
    m1 = recv(ch) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> "";
    m2 = tryRecv(ch) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> "";
    done_tag = taskJoin(t) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> "";
    _dr = chanDrop(ch);

    act = actorSpawn(0, (acc: <b>int</b>, delta: <b>int</b>) -&gt; acc + delta, 8);
    _a1 = actorSend(act, 10);
    _a2 = actorSend(act, 32);
    _processed = actorDrain(act);
    total = actorStop(act) <b>else</b> <b>#stopped</b> -&gt; <b><i>@sentinel</i></b> -1;

    m1 == "alpha" &amp;&amp; m2 == "beta" &amp;&amp; done_tag == "done" &amp;&amp; total == 42
}</code></pre>

---

## 4. Multiplexed `EventLoop` / `LoopGroup` & How Zed Replaces STM `atomic` / `with lock` / `with scope`

### 4.1 Why Zed Eliminates `atomic` STM, `with lock` Mutexes, and `with scope` Blocks

Zed eliminates shared mutable memory and data races by construction — all values are immutable under Perceus RC, so there are **no** user-level `atomic { ... }` STM keywords, `with lock` mutexes, or `with scope` thread-spawner keywords in the surface grammar (`zed/grammar/syntax.peg`). Instead, Zed provides strictly stronger, race-free primitives:

- **Lock-free snapshots & pure optimistic CAS (`zed/selfhost/rt/sync_ref.zed`):** Capability-scoped `SyncRefHandle` separates `O(1)` lock-free `get_snapshot()` reads, pure optimistic CAS updates (`update_pure`/`modify_pure`, statically gated on `!readsExternal && !writesExternal` — failing closed with `#effectfulUpdaterForbiddenInCas` so side effects can never re-run under CAS retries!), and serialized single-execution `update_effect`/`modify_effect`.
- **Structured lifetimes & cancellation (`zed/selfhost/rt/cancel_group.zed`):** Scoped `CancelGroup` / `CancelToken` (with `on_interrupt` hooks, `race_*`, and `delay_monotonic`), `par`/`par_map`, temporal `&&&`/`|||`, `EventLoop`/`LoopGroup`, and linear `mustConsume` / `onAbort` handle finalization replace ad-hoc `with scope` blocks and guarantee zero leaked objects or handles on normal or cancelled exits.

### 4.2 Multiplexed `EventLoop` and `LoopGroup` (`design/03-07`)

I/O-bound multi-source servers compose sockets, timers, file watchers, signals, and streams through `libzed::sys::event_loop` (`src/sys/event_loop/facade.zed`, `design/03-core-calculus-and-semantics/07-event-loops-and-multiplexed-io.md`):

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

---

## 5. Glitch-Free Reactive Waves, DBSP `Stream(T)`, and CALM `LVar`s

### 5.1 Glitch-Free Reactive Waves & 5-Tier Variability Staging

Incoming port events commit into discrete waves with monotonic timestamp `t` (`zed/selfhost/rt/reactive_dag{,_eval,_validate}.zed`, `design/05-compilation-and-runtime/05-runtime-and-parallelism.md` §5, `design/05-compilation-and-runtime/07-reactivity-and-staging-theory.md`):

- The runtime marks the reverse-dependency dirty cone, schedules dirty signal/reactive nodes in topological order (placing CALM barriers strictly at non-monotone operators), and publishes updated outputs atomically — guaranteeing **strict glitch freedom** (no observer sees half-updated derived state).
- Five-tier variability staging (`ChangeStratum`) automatically classifies expressions across constant folding, compile-time partial evaluation (`mix`), `InitOnce`/LICM hoisting, selective `@reactive` / `@memoized` Adapton early-cutoff memoization, and uncached hot recomputation.

### 5.2 DBSP Incremental `Stream(T)` Engine

`Stream(T)` pipelines execute identically over finite collections and live event streams (`incremental == batch` equivalence; `design/03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md`, `zed/selfhost/rt/zset*.zed`, `zed/selfhost/rt/reactive_dbsp_full/`):

- **Signed Z-set deltas (`ZBatch<K, V>`):** Persistent PAM-tree multisets with `i64` weights and static `distinct` elision (`zset_add`, `zset_negate`, `zset_distinct`, `zset_join`, `zset_filter`, `zset_map`).
- **Core ZIR operators:** First-class shared `Arrangement` indexes, `Diff`, `Integrate`, `Delay(k)` ($z^{-k}$ mapped to generations), `EnterScope` / `LeaveScope`, one-sided `StreamJoin` / `StreamSemijoin`, linear `k`-way `AltNeu` delta joins, and nested-stream incremental `fix`.
- **Event-time windows & watermarks:** `.window(width:, time:, lateness:, late: #drop)` closes windows deterministically by event-time watermarks; `.merge` and `.latest` compose streams with Naiad compile-time path-summary cycle verification.
- **Long-lived multi-output plans:** `DbspPlanHandle` supports atomic two-phase `prepare` / `commit` / `rollback` steps and canonical-tree float reductions that stay bit-identical to batch evaluation.

### 5.3 CALM Monotone `LVar`s & Bounded Join-Semilattices

`zed/lib/lattices/calm_lattices.zed` provides five pure-Zed (`PortCaps = []`) finite-height join-semilattices (`MaxIntLattice`, `MinIntLattice`, `BoolOrLattice`, `SetUnionLattice`, `MapUnionLattice`) with explicit overflow `#top` states, `HeightWitness` ascending-chain termination proofs, monotone `LVar` cells (`put`/`join`, freeze barriers, `ThresholdRead = LatticeVal | #notYetFinal | #latticeMismatch`), and quorum commitment-lane state (`QuorumState`, `QuorumCommitResult = #approved(QuorumSigner) | #rejected(QuorumSigner) | #notYetFinal`):

<pre><code>PortCaps = [];

<b>import</b> lattices.calm_lattices.{
    LVar,
    MaxIntLattice,
    SetUnionLattice,
    QuorumState,
    ThresholdRead,
};

<i>/// Demonstrates a bounded MaxIntLattice join without coordination barriers (CALM monotone).</i>
max_join(a: MaxIntLattice, b: MaxIntLattice) -&gt; MaxIntLattice = MaxIntLattice(
    val: <b>if</b> a.val &gt;= b.val <b>then</b> a.val <b>else</b> b.val,
    min_val: a.min_val,
    max_val: a.max_val,
);

<i>/// Aggregates a sequence of monotonic readings into a single bounded lattice value.</i>
fold_readings(xs: [<b>int</b>], lo: <b>int</b>, hi: <b>int</b>) -&gt; MaxIntLattice = <b>loop</b> i {
    <b>initial</b> .acc = MaxIntLattice(val: lo, min_val: lo, max_val: hi);
    <b>while</b> i &lt; xs.len;
    raw = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; <b><i>@sentinel</i></b> lo;
    clamped = <b>if</b> raw &lt; lo <b>then</b> lo <b>else</b> <b>if</b> raw &gt; hi <b>then</b> hi <b>else</b> raw;
    .acc' = max_join(.acc, MaxIntLattice(val: clamped, min_val: lo, max_val: hi));
}.acc;</code></pre>
