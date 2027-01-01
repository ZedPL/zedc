# Concurrency and Blocking

Quick-start wiki reference for Zed's colorless implicit-async 3-state blocking lattice, M:N park-on-block work-stealing scheduler + OS reactors, built-in `spawn` tasks, stateful actors, and MPMC channels, deterministic `par` / `par_map`, multiplexed `EventLoop` / `LoopGroup`, reactive waves, DBSP `Stream(T)`, and CALM `LVar` lattices. For full lattice definitions, scheduler state machines, and source citations, see [`CONCURRENCY_BLOCKING_AND_REACTIVE.md`](../v091_features/CONCURRENCY_BLOCKING_AND_REACTIVE.md) and [`MN_PARK_SCHEDULER_DESIGN.md`](../v091_features/MN_PARK_SCHEDULER_DESIGN.md).

- **Related Wiki Pages:** [Language Features](./Language-Features-v091.md) | [Networking and Persistence](./Networking-and-Persistence.md)
- **Ecosystem:** <https://zedpl.org/> | [`ZedPL/zedc`](https://github.com/ZedPL/zedc) | [`ZedPL/libzed`](https://github.com/ZedPL/libzed) | [`ZedPL/libzed-framework`](https://github.com/ZedPL/libzed-framework)

## 1. Zero Function Coloring, 3-State Blocking Lattice, & M:N Park-on-Block

Zed has **no `async`/`await` keywords** and **no `@blocking` keyword**. Port operations default to blocking and park their continuation threadlessly on `#block` in the pure-RT M:N work-stealing scheduler (`zed/prelude/rt_exports_s1_gap/s1_gap_sched_park.zed`, `s1_gap_sched_reactor.zed`: Chase-Lev carrier deques, lost-wakeup-free atomic permits, blocking FFI offload, and OS readiness reactors for `io_uring`/`epoll`, `kqueue`, IOCP/`WSAPoll`, and WASI `poll_oneoff`), immediately freeing the OS carrier slot for runnable tasks.

Static blocking propagation computes a monotone interprocedural fixpoint (`zed/selfhost/stage1_driver/static_blocking_prop.zed` + `zed/selfhost/check/order_facet/nonblocking.zed`), surfaces badges in LSP hover/inlay hints (`host_lsp_blocking.zed`, `hover_inlay.zed`), and drives zero-overhead lowering (`zed/selfhost/stage1_driver/lower_park_yield.zed`):

| Interprocedural Lattice State | FFI / Port Trust Grade | Lowering & Runtime Overhead |
| --- | --- | --- |
| `#nonBlocking` | `#nonblocking` (`O(1)` never-blocking on all live paths, including `with release(f)`) | **Elided (`0` park checks, `0` scheduler symbols)** |
| `#mayBlock` | `#assumedNonblocking(fn, span)` or conditional blocking call edge (`fn A -> (conditional) fn B`) | Emits park check on `#portIo` / `#channelWait` / `#lockWait` / `#timerWait` / `#ffiOffload`; rejected under `@nonblocking` / `--strict` |
| `#blocking` | `#blocking(reason, span)` (unconditional port op, unannotated FFI, blocking release, or blocking callee) | Parks green task threadlessly (`s1_sched_park_*`) and reuses OS carrier slot |

Annotate fast `O(1)` paths with `@nonblocking` (or `@stateless`) to guarantee they never call blocking ports, unbounded loops, or unverified FFI; violations report the exact live witness chain (`fn A -> (conditional) fn B -> port read p`).

## 2. Picking the Right Concurrency Tool

```mermaid
%%{init: {'flowchart': {'wrappingWidth': 320, 'padding': 16, 'nodeSpacing': 28, 'rankSpacing': 40}}}%%
flowchart TD
    Q["`**What kind of concurrency do you need?**`"] -->|"CPU-bound pure compute"| P["`**par / par&#95;map + HeartbeatScheduler**
    Bit-identical 1-core == N-core`"]
    Q -->|"Message passing / stateful isolation"| A["`**spawn / actorSpawn + Channels**
    chanBounded / chanUnbounded with Perceus RC handoff`"]
    Q -->|"Multiplexed sockets / timers / IPC"| E["`**EventLoop + LoopGroup + BiChannel**
    io&#95;uring / epoll / kqueue / IOCP / poll&#95;oneoff`"]
    Q -->|"Incremental streaming & reactive state"| D["`**Reactive Waves + DBSP Stream(T)**
    ZBatch deltas, .window, Arrangement`"]
    Q -->|"Coordination-free distributed state"| L["`**CALM LVar & Join-Semilattices**
    calm&#95;lattices.zed`"]
```

- **Pure data parallelism:** Use `par [e0, e1, ...]` / `par_map(xs, f)` or `libzed::sys::parallel` (`choose_fork_mode`, `partition_chunks`). Results gather in ascending slot order with zero data races and `live_objects() == 0`.
- **Actors, tasks, & MPMC channels:** Use built-in `chanBounded(cap)` / `chanUnbounded()`, `send`/`recv`/`tryRecv`/`chanClose`/`chanDrop`, `spawn(() -> ...)`/`taskJoin`/`taskDrop`, and `actorSpawn`/`actorSend`/`actorStep`/`actorDrain`/`actorState`/`actorStop` (`s1_gap_actor_chan.zed` — ticket-locked MPMC rings with static Perceus RC handoff and `0` leaks).
- **Lock-free state & structured lifetimes:** Immutable values + `SyncRefHandle` (lock-free snapshots, pure CAS `update_pure`, single-exec `update_effect`) + `CancelGroup`/`CancelToken` + linear `mustConsume`/`onAbort` (`static_must_consume*.zed`, `lower_must_consume.zed`) eliminate data races and leaked resources across normal or abnormal exits.
- **I/O multiplexing:** Attach sockets, timers, processes, and streams to `EventLoop` with explicit `WaitMode` (`#registered(#level | #edge)`, `#poll(interval:)`, or `#blocking(workers:)`). Bounded queues apply threadless OS backpressure, and `LoopGroup` rejects channel deadlock cycles statically (`E_EVENT_LOOP_CHANNEL_DEADLOCK_CYCLE`).
- **Reactive waves, DBSP streams, & CALM lattices:** Glitch-free topological dirty-cone wave updates (`reactive_dag.zed`), DBSP `Stream(T)` signed Z-sets (`ZBatch<K, V>`), and `calm_lattices.zed` (`MaxIntLattice`, `MinIntLattice`, `BoolOrLattice`, `SetUnionLattice`, `MapUnionLattice`, `LVar`, `QuorumState`).

<pre><code>PortCaps = [];

<b>import</b> src.sys.parallel.{ChunkSpan, ForkMode, choose_fork_mode, partition_chunks};

<i>/// Plans deterministic worker chunks when estimated work exceeds tau_fork (30 us).</i>
plan_parallel_work(items: <b>int</b>, est_us: <b>int</b>, workers: <b>int</b>) -&gt; [ChunkSpan] {
    mode = choose_fork_mode(est_us, 30, workers);
    <b>match</b> mode {
        <b>#inline</b> -&gt; partition_chunks(items, 1),
        <b>#guarded</b>(_) -&gt; partition_chunks(items, workers),
        <b>#always</b> -&gt; partition_chunks(items, workers),
    }
}</code></pre>
