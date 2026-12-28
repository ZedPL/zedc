# Concurrency and Blocking

Quick-start wiki reference for Zed's colorless implicit-async blocking lattice, M:N park-on-block work-stealing scheduler + OS reactors, built-in `spawn` tasks, stateful actors, and MPMC channels, deterministic `par` / `par_map`, multiplexed `EventLoop` / `LoopGroup`, reactive waves, DBSP `Stream(T)`, and CALM `LVar` lattices. For full lattice definitions, invariants, and source citations, see [`CONCURRENCY_BLOCKING_AND_REACTIVE.md`](../v091_features/CONCURRENCY_BLOCKING_AND_REACTIVE.md).

- **Related Wiki Pages:** [Language Features](./Language-Features-v091.md) | [Networking and Persistence](./Networking-and-Persistence.md)
- **Ecosystem:** <https://zedpl.org/> | [`ZedPL/zedc`](https://github.com/ZedPL/zedc) | [`ZedPL/libzed`](https://github.com/ZedPL/libzed)

## 1. Zero Function Coloring, `@nonblocking`, & M:N Park-on-Block

Zed has **no `async`/`await` keywords** and **no `@blocking` keyword**. Port operations default to blocking and park their continuation threadlessly on `#block` over OS readiness reactors (`io_uring`/`epoll` on Linux, `kqueue` on macOS, IOCP/`WSAPoll` on Windows, `poll_oneoff` on WASI), immediately returning the OS carrier thread to the Heartbeat work-stealing scheduler (M:N park-on-block carrier reuse). Blocking capability is tracked via the 3-state monotone lattice in `zed/selfhost/check/order_facet/nonblocking.zed` and surfaced via LSP hover/inlay hints (`hover_inlay.zed`) and real-time call-graph checks (`realtime_check.zed`):

| Lattice State | Meaning |
| --- | --- |
| `#nonblocking` | Statically verified `O(1)` never-blocking along every live path (including implicit `with release(f)` handlers). |
| `#assumedNonblocking(fn, span)` | Reaches an `@foreign` function annotated `@nonblocking` / `@stateless` (flagged under `--strict`). |
| `#blocking(reason, span)` | Reaches a port op (`#blockingPortOp`), unannotated FFI (`#unannotatedForeign`), blocking release, or blocking callee. |

Annotate fast `O(1)` paths with `@nonblocking` (or `@stateless`) to guarantee they never call blocking ports or FFI; violations report the exact live call chain.

## 2. Picking the Right Concurrency Tool

```mermaid
flowchart TD
    Q["What kind of concurrency do you need?"] -->|"CPU-bound pure compute"| P["par / par_map + HeartbeatScheduler (bit-identical 1-core == N-core)"]
    Q -->|"Message passing / stateful isolation"| A["spawn / actorSpawn + chanBounded / chanUnbounded (Perceus RC handoff)"]
    Q -->|"Multiplexed sockets / timers / IPC"| E["EventLoop + LoopGroup + BiChannel (io_uring/epoll/kqueue/IOCP/poll_oneoff)"]
    Q -->|"Incremental streaming & reactive state"| D["Reactive waves + DBSP Stream(T) (ZBatch deltas, .window, Arrangement)"]
    Q -->|"Coordination-free distributed state"| L["CALM LVar & bounded join-semilattices (calm_lattices.zed)"]
```

- **Pure data parallelism:** Use `par [e0, e1, ...]` / `par_map(xs, f)` or `libzed::sys::parallel` (`choose_fork_mode`, `partition_chunks`). Results gather in ascending slot order with zero data races and `live_objects() == 0`.
- **Actors, tasks, & MPMC channels:** Use built-in `chanBounded(cap)` / `chanUnbounded()`, `send`/`recv`/`tryRecv`/`chanClose`/`chanDrop`, `spawn(() -> ...)`/`taskJoin`/`taskDrop`, and `actorSpawn`/`actorSend`/`actorStep`/`actorDrain`/`actorState`/`actorStop` (`s1_gap_actor_chan.zed` — ticket-locked MPMC rings with static Perceus RC handoff and `0` leaks).
- **Lock-free state & structured lifetimes (no STM `atomic` / `with lock` / `with scope`):** Immutable values + `SyncRefHandle` (lock-free snapshots, pure CAS `update_pure`, single-exec `update_effect`) + `CancelGroup`/`CancelToken` + linear `mustConsume`/`onAbort` eliminate data races without mutable locks or STM side-effect rollbacks.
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
