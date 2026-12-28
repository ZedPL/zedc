# Zed M:N Park-on-Block Green-Task Scheduler & Event Reactor

## 1. Architectural Mandate: Uncolored Blocking, Zero Carrier Pinning

Zed rejects function coloring (`async` / `await`). Blocking and non-blocking code share identical surface syntax and types. Whenever a green task executes a `#blocking` port operation, socket read/write, timer wait, channel receive, LVar wait, or lock acquisition that cannot complete immediately, the runtime **parks the task** and **immediately reuses its OS carrier slot** for other runnable work until a signal or OS readiness event unparks it.

Unlike legacy OS-thread-pinned runtimes (e.g. old Java `synchronized` pinning), Zed's channels, locks, timers, and non-blocking OS sockets all park cooperatively in user space against Zed's work-stealing scheduler and OS event reactor—with **zero C shims** and **zero libc**.

## 2. Green-Task State Machine & Lost-Wakeup-Free Handshake

Every green task owns a lightweight 128-byte descriptor (`s1_gap_sched_park.zed`) tracking its lifecycle state (`RUNNABLE`, `RUNNING`, `PARKING`, `PARKED`, `CANCELLED`, `DONE`), atomic unpark permit (`permit`), wait metadata, continuation stage, and Perceus RC-managed captured environment pointer (`env_rc_ptr`).

```mermaid
stateDiagram-v2
    [*] --> RUNNABLE : "s1_sched_spawn()"
    RUNNABLE --> RUNNING : "Carrier pop / steal"
    RUNNING --> PARKING : "s1_sched_park() entered"
    PARKING --> RUNNING : "permit > 0 (fast-path consumed)"
    PARKING --> PARKED : "permit == 0 (carrier slot freed)"
    PARKED --> RUNNABLE : "s1_sched_unpark() / epoll / timer"
    RUNNABLE --> CANCELLED : "s1_sched_cancel() (drop RC env)"
    PARKING --> CANCELLED : "s1_sched_cancel() (drop RC env)"
    PARKED --> CANCELLED : "s1_sched_cancel() (deregister fd + drop RC env)"
    RUNNING --> DONE : "finish_task() (drop RC env)"
    CANCELLED --> [*]
    DONE --> [*]
```

### Lost-Wakeup-Free Permit Protocol

A classic scheduler hazard occurs when a producer calls `unpark(T)` *after* `T` observes an empty channel/socket (`EAGAIN`) but *before* `T` finishes transitioning to `PARKED`. Zed eliminates lost wakeups using a per-task atomic permit (`__rt_atomic_add_u64`):

1. **`s1_sched_unpark(T)`**: Atomically increments `T.permit`. If `T.state` is `PARKED` or `PARKING`, it clears `T.permit = 0`, transitions `T.state = RUNNABLE`, and enqueues `T` onto a carrier ready deque. If `T.state` is still `RUNNING` or `RUNNABLE`, `T.permit` remains `> 0`.
2. **`s1_sched_park(T, wait_kind, wait_obj)`**: Transitions `T.state` from `RUNNING` to `PARKING`, then checks `T.permit`.
   - If `T.permit > 0`, it consumes the permit (`T.permit = 0`), restores `T.state = RUNNING`, and returns `1` immediately—**never sleeping**.
   - If `T.permit == 0`, it transitions `T.state = PARKED`, records `(wait_kind, wait_obj)`, clears `T.carrier_id = -1`, and returns `0`, immediately releasing the carrier slot.

## 3. Work-Stealing N-Carrier Pool & Live OS Event Reactor

```mermaid
sequenceDiagram
    participant C0 as "Carrier Slot 0"
    participant TA as "Task A (Socket Read)"
    participant TB as "Task B (Compute)"
    participant EP as "Linux epoll Reactor"

    C0->>TA: "Execute fiber step"
    TA->>EP: "try_recv_u64() -> -EAGAIN"
    TA->>EP: "epoll_ctl(ADD, fd, EV_READ, tid=A)"
    TA->>C0: "s1_sched_park(WAIT_PORT_FD) -> carrier freed"
    C0->>TB: "Pop/steal Task B immediately"
    TB->>C0: "Complete Task B -> TASK_DONE (drop RC env)"
    EP-->>C0: "epoll_wait() -> EV_READ token=A"
    C0->>TA: "s1_sched_unpark(A) -> RUNNABLE"
    C0->>TA: "Resume Task A -> recv_u64() succeeds -> DONE"
```

- **Carrier Deques (`s1_gap_sched_park.zed`)**: Each of the `N` carrier slots (`1..16`) owns a 128-slot Chase-Lev circular ready deque (`C_TOP`, `C_BOT`). Local pushes spill cleanly into a 512-slot global overflow FIFO ring. On each step, a carrier pops LIFO from its own deque (cache-hot), falls back to the global FIFO ring, and finally steals FIFO from peer carriers' deque tops.
- **Live Linux `epoll` + Portable Reactor Hooks (`s1_gap_sched_reactor.zed`)**: Uses raw Linux x86-64 syscalls (`epoll_create1` = 291, `epoll_ctl` = 233, `epoll_wait` = 232, `accept4` = 288, `clock_gettime` = 228) via `__rt_syscall6` with packed 12-byte `struct epoll_event` buffers. Portable backend dispatch hooks are wired for macOS/BSD `kqueue` (`REACTOR_BACKEND_KQUEUE`), Windows IOCP (`REACTOR_BACKEND_IOCP`), and WASI `poll_oneoff` (`REACTOR_BACKEND_WASI_POLL`).
- **Zero-Pinning Wait Queues**: Channels (`MAX_CHANS = 128`) and locks (`MAX_LOCKS = 64`) use intrusive FIFO waiter lists (`T_NEXTW`) directly in task descriptors. Fast paths succeed without parking; contended paths push the task to the wait queue and yield the carrier immediately.
- **Blocking FFI Offload Queue**: Opaque `@foreign("c")` calls cannot be safely parked mid-frame. Instead, `s1_ffi_offload_submit` / `s1_ffi_offload_drain_one` parks the green task (`WAIT_FFI`) and offloads the foreign call to a bounded offload ring, keeping all carrier slots unpinned.

## 4. Zero-Overhead `#nonBlocking` Compiler Lowering

`zed/selfhost/stage1_driver/lower_park_yield.zed` connects the static 3-state blocking checker (`#nonBlocking`, `#mayBlock`, `#blocking`) directly to Low-ZIR lowering (`IrBuilder` + `ExtPool`):

| Caller Classification | Callee Classification | Site Kind | Lowered IR | Runtime Overhead |
| :--- | :--- | :--- | :--- | :--- |
| `#nonBlocking` | any | any | **Elided (`emit_park = false`)** | **0 instructions, 0 ext symbols** |
| `#mayBlock` / `#blocking` | `#nonBlocking` | any | **Elided (`emit_park = false`)** | **0 instructions, 0 ext symbols** |
| `#mayBlock` / `#blocking` | `#blocking` / `#mayBlock` | `#portIo` | `IR_CALL s1_sched_park_port` | Park on `EAGAIN` |
| `#mayBlock` / `#blocking` | `#blocking` / `#mayBlock` | `#channelWait` | `IR_CALL s1_sched_park_chan` | Park on empty channel |
| `#mayBlock` / `#blocking` | `#blocking` / `#mayBlock` | `#lockWait` | `IR_CALL s1_sched_park_lock` | Park on contended lock |
| `#mayBlock` / `#blocking` | `#blocking` / `#mayBlock` | `#timerWait` | `IR_CALL s1_sched_park_timer` | Park until deadline |
| `#mayBlock` / `#blocking` | `#blocking` / `#mayBlock` | `#ffiOffload` | `IR_CALL s1_ffi_offload_submit` | Offload opaque `@foreign("c")` |

Because `#nonBlocking` functions never emit park checks or intern scheduler symbols in `ExtPool`, pure compute hot loops pay **zero** scheduler overhead.

## 5. Perceus RC Soundness

Every green task can own a Perceus reference-counted environment or continuation frame (`T_ENV`). Both `finish_task` (normal completion) and `s1_sched_cancel` (cancellation while `RUNNABLE`, `PARKING`, or `PARKED`) unconditionally invoke `drop_task_env` (`s1_rc_drop`) and zero `T_ENV` before releasing the task, and `s1_sched_destroy` sweeps any remaining live task environments before unmapping scheduler pages. This guarantees `s1_verify_live_zero() == 1`, `s1_heap_live_objects() == 0`, and 0 Valgrind errors/leaks.
