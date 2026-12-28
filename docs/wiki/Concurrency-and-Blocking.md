# Concurrency and Blocking (`v0.9.1`)

Quick-start wiki reference for Zed `v0.9.1`'s colorless implicit-async blocking lattice, deterministic `par` / `par_map`, multiplexed `EventLoop` / `LoopGroup` channels, DBSP `Stream(T)`, and CALM `LVar` lattices. For full lattice definitions, invariants, and source citations, see [`CONCURRENCY_BLOCKING_AND_REACTIVE.md`](../v091_features/CONCURRENCY_BLOCKING_AND_REACTIVE.md).

- **Related Wiki Pages:** [Language Features (`v0.9.1`)](./Language-Features-v091.md) | [Networking and Persistence](./Networking-and-Persistence.md)
- **Ecosystem:** <https://zedpl.org/> | [`ZedPL/zedc`](https://github.com/ZedPL/zedc) | [`ZedPL/libzed`](https://github.com/ZedPL/libzed)

## 1. Zero Function Coloring & `@nonblocking`

Zed has **no `async`/`await` keywords** and **no `@blocking` keyword**. Port operations suspend threadlessly on `#block`, and the compiler tracks blocking capability via the 3-state monotone lattice in `zed/selfhost/check/order_facet/nonblocking.zed`:

| Lattice State | Meaning |
| --- | --- |
| `#nonblocking` | Statically verified never-blocking along every live path (including implicit `with release(f)` handlers). |
| `#assumedNonblocking(fn, span)` | Reaches an `@foreign` function annotated `@nonblocking` / `@stateless` (flagged under `--strict`). |
| `#blocking(reason, span)` | Reaches a port op (`#blockingPortOp`), unannotated FFI (`#unannotatedForeign`), blocking release, or blocking callee. |

Annotate fast O(1) paths with `@nonblocking` (or `@stateless`) to guarantee they never call blocking ports or FFI; violations report the exact live call chain.

## 2. Picking the Right Concurrency Tool

```mermaid
flowchart TD
    Q["What kind of concurrency do you need?"] -->|"CPU-bound pure compute"| P["par / par_map + HeartbeatScheduler (bit-identical 1-core == N-core)"]
    Q -->|"Multiplexed sockets / timers / IPC"| E["libzed::sys::event_loop (EventLoop + LoopGroup + BiChannel)"]
    Q -->|"Incremental streaming queries"| D["DBSP Stream(T) (ZBatch deltas, .window, Arrangement)"]
    Q -->|"Coordination-free distributed state"| L["CALM LVar & bounded join-semilattices (calm_lattices.zed)"]
```

- **Pure data parallelism:** Use `par [e0, e1, ...]` / `par_map(xs, f)` or `libzed::sys::parallel` (`choose_fork_mode`, `partition_chunks`). Results gather in ascending slot order with zero data races and `live_objects() == 0`.
- **I/O multiplexing:** Attach sockets, timers, processes, and streams to `EventLoop` with explicit `WaitMode` (`#registered(#level | #edge)`, `#poll(interval:)`, or `#blocking(workers:)`). Bounded queues (`DEFAULT_HIGH_WATER = 4_096`) apply threadless OS backpressure, and `LoopGroup` statically rejects channel deadlock cycles (`E_EVENT_LOOP_CHANNEL_DEADLOCK_CYCLE`).
- **Reactive & incremental streams:** `Stream(T)` pipelines use DBSP signed Z-sets (`ZBatch<K, V>`) with glitch-free topological dirty-cone wave updates so `incremental == batch`.
- **CALM lattices:** `zed/lib/lattices/calm_lattices.zed` provides `MaxIntLattice`, `MinIntLattice`, `BoolOrLattice`, `SetUnionLattice`, `MapUnionLattice`, `LVar`, and `QuorumState`.

```zed
PortCaps = [];

import src.sys.parallel.{ChunkSpan, ForkMode, choose_fork_mode, partition_chunks};

/// Plans deterministic worker chunks when estimated work exceeds tau_fork (30 us).
plan_parallel_work(items: int, est_us: int, workers: int) -> [ChunkSpan] {
    mode = choose_fork_mode(est_us, 30, workers);
    match mode {
        #inline -> partition_chunks(items, 1),
        #guarded(_) -> partition_chunks(items, workers),
        #always -> partition_chunks(items, workers),
    }
}
```
