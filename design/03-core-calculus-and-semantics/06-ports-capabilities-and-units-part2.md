# Ports, Capabilities, and Compilation Units (Part 2 (§6.7–§6.11))

> **Previous:** [Part 1 (§6.1–§6.6)](./06-ports-capabilities-and-units.md)

## 6.7 Test Doubles, `@nonblocking`, Time, Event Classes, and Logging

- **Test tables with port doubles (`test with p = e { rows }`):** Substitutes
  in-memory values/functions for top-level stores, `main::files`, or prelude
  constructors during test rows (zero runtime cost; written ports checked via
  result record `{ result:, portName: }`).
- **`@nonblocking` (`O(1)` Opt-In vs. Default-Blocking Ports):** Every port operation (`#blockingPortOp(p)`), unannotated `@foreign` call (`#unannotatedForeign(f)`), implicit last-use `with release(f)` destructor (`#blockingReleaseHandler(h)`), and transitive blocking callee (`#blockingCallee(c)`) **defaults to blocking** — Zed has **no** `async`, `await`, or `@blocking` surface keywords, eliminating function coloring. Opt-in `@nonblocking` (and `@stateless`, which implies `@nonblocking`) enforces `O(1)` never-blocking execution along every live path through a strict 3-state monotone lattice (`zed/selfhost/check/order_facet/nonblocking.zed`):
  - **`#nonblocking`:** Statically verified never-blocking on every live path (dead/pruned branches excluded; any port touched inside a `@nonblocking` function MUST carry both `nonblocking` and a non-blocking overflow policy `#full`, `#dropOldest`, or `#dropNewest` — never `#block`).
  - **`#assumedNonblocking(foreign_name, span)`:** Reaches a trusted `@foreign` declaration annotated `@nonblocking` / `@stateless` (flagged as an error `e_nonblocking_assumed_strict` under `--strict`).
  - **`#blocking(BlockingReason, span)`:** Reaches a blocking port op, unannotated FFI call, blocking release handler, or live conditional branch calling a blocking callee (total order `#nonblocking < #assumedNonblocking < #blocking` via `nonblocking_join`). Calling a `#blocking` callee from `@nonblocking` emits `NonblockingViolation` (`e_nonblocking_violation`) with the exact live `call_chain` witness; blocking status propagates transitively via `f::blocking`.
- **Time & Low-Overhead Nanosecond Monotonic Timer (`monotonic_ns_fast` / `Timer`):**
  `type Duration = rat with units("s");` and `struct Instant { s: Duration }`
  measure elapsed monotone SI seconds (`CLOCK_BOOTTIME`, counting suspends).
  Calendar `Timestamp` (`wallTime()`, `CLOCK_REALTIME`) never implicitly
  converts to `Instant`. For low-overhead elapsed-time measurement and
  profiling distinct from wall-clock `CLOCK_REALTIME` (immune to NTP/DST jumps
  and wall-clock syscall overhead), **`monotonic_ns_fast()`** and the
  value-threaded **`Timer`** (`libzed.sys.timer`: `InstantNs`, `DurationNs`,
  `timer_start`, `timer_sample`, `timer_lap`, `timer_reset`, `elapsed_ns`,
  `checked_sub` -> `| #nonMonotonic`, `clamp_monotonic`, returning
  `(delta, next_timer)` for zero-alloc `RC == 1` in-place reuse) dispatch at
  stratum `S0` via `#monoTimerFast` / `TimerPlan` (`avoids_wall_clock: true`):
  - **Linux:** vDSO `clock_gettime(CLOCK_MONOTONIC)` (with `CLOCK_MONOTONIC_RAW`
    fallback) — zero-syscall userspace read;
  - **macOS:** `clock_gettime_nsec_np(CLOCK_UPTIME_RAW)` (with
    `mach_continuous_time` + overflow-safe `mach_ticks_to_ns` fallback);
  - **Windows:** 128-bit overflow-safe split-scaled `QueryPerformanceCounter`
    (`(ticks div freq) * 1e9 + ((ticks mod freq) * 1e9) div freq`,
    `qpc_scale_ns` / `qpc_scale_checked` -> `#invalidFrequency | #negativeTicks`),
    bypassing `GetSystemTimePreciseAsFileTime`;
  - **WASI:** `clock_time_get(MONOTONIC, 1)` (bypassing `CLOCKID_REALTIME`).
- **Event classes & input devices:** Push ports accept `with priority(n)`,
  `with coalesce(f | #latest)`, and `with cancel(triggerPort, pred)` (all
  recorded as arrival order for replay). Standard input device kinds (`Pointer`,
  `Keys`, `Midi`, `Camera`, `Audio` with `#late` acks, `Sensors`) use these
  same classes.
- **Logging (`log <- e`, `@log`, `@log(#off)`):** `log` is write-only, passes
  text through `escaped()` and `textLines` prefixed by `<keypath> `, and
  forbids non-speculable port ops inside `e`. **Precise mode** (debug default)
  emits lines identically to the reference evaluator in keypath order;
  **as-observed mode** (optimized default) emits in execution order and writes
  `<region-keypath> discarded` if a speculated region that logged is cancelled.
  Runtime-switched expensive message arguments take a zero-arg thunk
  `() -> Utf8String` (call-by-value discipline).

---

## 6.8 Stored Collections and Schema Agreement

**Normative.** Attaching `with store(postgres(...))`, `with store(file(path, format))`
(requiring a `Codec` for read-write stores), or `with store(kv(endpoint))`
elaborates the collection to a `port`:

1. Fusion, erasure, and retention inference stop at the store boundary (reads
   stay demand-driven; queries push down to the store's index/planner).
2. The `store` facet never propagates to derived collections.
3. Every `store` names a **compile-time pinned schema artifact** (e.g.,
   `sql("db/orders.sql")` — never a live database at compile time), elaborating
   to `K ->? V` with mandatory non-null primary key / unique index (preserving
   `#notFound` for missing rows vs stored `#none` for SQL `NULL`).

### Bidirectional Subtyping Agreement and Drift Handshake

- **Reads:** Require `StoreRow <: ProgramRow` (width subtyping allows
  projecting only needed columns).
- **Writes:** Require `ProgramRow <: StoreRequiredCols` (covering every
  `NOT NULL` column without a default, checking widths like `varchar(80)` and
  `int32` at compile time).
- **Collisions:** On `#transactional` stores, a unique constraint can discharge
  a remap collision via a checked `| #collision` return type (disallowed under
  `#raw`).
- **Startup catalog handshake:** Before the first query, the runtime compares a
  fingerprint of the **used columns** against the live catalog (failing loudly
  on schema drift; opt-out `check: #off` is logged as `Assumed(site)`).
- **Generation transactions:** Primed updates to stored collections accumulate
  a delta and commit wave-atomically at the generation boundary (no `initial`
  statement required; opt-out `commit: #perWrite`).

---

## 6.9 Boundedness, Derived Queue Sizes, and Port Overflow Policies

**Normative.** Every accumulating collection or queue must be bounded.

### Overflow Policies Belong Strictly to Ports

Only a port's own input/output/call buffer may declare `with bound(n, overflow: policy)`
(`#block`, `#dropOldest`, `#dropNewest`, `#full`; or `bound(#window)` matching
derived reader look-ahead). Declaring `overflow:` on a non-port value is
rejected — **no blocking data structure can be written in pure Zed**.

| Port Kind | Default Policy (Explicit in Kind Decl) | Permitted Policies |
|---|---|---|
| Pausable input (`stdin`, `files`, child `stdout`/`stderr`, socket `input`) | `bound(#window, overflow: #block)` | `#block`, `#dropOldest`, `#dropNewest` |
| `listen` | `bound(#window, overflow: #block)` | `#block`, `#dropNewest` |
| Outputs (`stdout`, `stderr`, file write, child `stdin`, socket `output`, `log`) | `bound(#window, overflow: #block)` | `#block`, `#full`, `#dropOldest`, `#dropNewest` |
| Call ports (store, FFI, peer, `randomBytes`) | `bound(#window, overflow: #block)` | `#block`, `#full` |
| Non-pausing sources (`clock`, input devices, datagram socket) | **None** (must declare policy or `coalesce`) | `#dropOldest`, `#dropNewest`, `coalesce` |
| `m.signals` | Fixed 1 unread slot per signal (second stops run) | None |

- **`v::batches`:** A read-only input view returning `Stream([T])` of non-empty
  arrival batches up to the port's bound (recorded for replay).
- **Threadless M:N park-on-block carrier reuse:** Waiting on `#block` (whether
  on a socket read/accept/connect, a full bounded output buffer, or an empty
  input stream) never pins a 1:1 OS thread or busy-polls. Instead, the runtime
  parks the logical region continuation on a FIFO waiter list, arms or disarms
  readiness interest in the target OS reactor (`io_uring`/`epoll` on Linux,
  `kqueue` on macOS, IOCP/`WSAPoll` on Windows, `poll_oneoff` on WASI — e.g.
  toggling `EPOLLIN` off when a bounded queue hits high water), and immediately
  returns the OS carrier thread to the Heartbeat work-stealing scheduler to run
  other ready tasks. When readiness or queue space resumes, the parked
  continuation is re-enqueued onto a carrier thread with exact Perceus RC
  preservation. On single-core, `--no-threads`, or `wasm32` targets, `S0`
  collapses the scheduler to cooperative single-thread `SerialScheduler`
  (`0 B` thread-pool overhead).

### Derived Internal Queue Sizes and Deadlock Freedom

For any internal stream queue `q` with smallest enclosing writer region `W`,
its **derived size** is `1 + max key pushed to q ordered before any non-q value
of W read outside W` (`1` if none), computed in `O(n + e)` via one reverse
topological pass. Holding every queue at least at its derived size eliminates
artificial capacity wait cycles (proved by marked-graph token conservation).
Writing `bound(n)` without `overflow:` on an internal queue checks
`n >= derived_size` at compile time.

### Carried State Inside Loops and Recursions

Identified via Tarjan SCCs + offline LCA (`O((R + Q)·α(R))`). A collection both
written and read inside a loop or recursion is **carried state** (blocking
structures are forbidden inside cycles) and must prove bounded growth by one of
three rules:
1. The loop/recursion has a proven step or call bound.
2. Each step removes at least as many entries as it adds.
3. Each entry added maps 1-to-1 to a fresh key inserted into an input-bounded
   domain (e.g., DFS worklist paired with a visited set over graph nodes).

---

## 6.10 Capability Grants and Foreign Library Tables

**Normative.** A unit under a different package root than its importer is a
**dependency**. With no grant, a dependency reaches **no** foreign library,
store, or self-declared port (ports passed as call arguments need no grant).

- **`grants` in `zed.manifest`:**
  `grants = "vendor.geo: foreign(c); vendor.db: store(postgres), port(Socket);";`
  Grants are **transitive and intersectional**: every manifest along an import
  chain must grant a reached capability (`O(c + p log g)` reachability walk
  from `main` or library exports). Own-unit `foreign(lib)` entries also
  authorize foreign assertions under `--strict`. Short manifest aliases
  canonicalize deterministically to their `port(...)` forms during grant
  matching (`zed/selfhost/resolve/manifest.zed::Capability::canonical`):
  `fs` → `port(Files)`, `clock` → `port(Clock)`, `rand` → `port(Random)`,
  `proc` → `port(Process)`, `net` → `port(Socket)`, and `pmu` / `bench` →
  `port(Pmu)`.
- **`libraries` in `zed.manifest`:**
  `libraries = "sqlite: x86_64-linux = libsqlite3.so.0, x86_64-windows = sqlite3.dll;";`
  The **root package's** table alone maps `@foreign` library names per target
  (`<arch>-<system>`), preventing dependencies from redirecting granted names.
  `c` is reserved for the target's C library; conflicting dependency mappings
  stop the build; declaring one C symbol under two library names resolving to
  the same physical file is rejected (`O(d log d)`). Both `grants` and
  `libraries` enter the build's content address.

---

## 6.11 Compilation Units, Imports, and Content-Address Pins

**Normative.**

- **Units and manifest:** Each `.zed` file is a static namespace named by its
  dotted path from the nearest enclosing `zed.manifest` (holding string-literal
  bindings only: `prelude`, `grants`, `libraries`, `compiler`, `options`,
  `cprefix`, `version`). Units are not first-class values.
- **Declarations only at top level:** A unit's top level accepts declarations
  only (no top-level pushes, `while`/`until`/`break`/`return`, or executable
  statements — eliminating import-time side effects).
- **Visibility (`local`):** Top-level declarations are exported by default;
  `local` hides a declaration (or a `struct` field!) from external naming
  without changing structural equality, hashing, or printing. Outside its
  defining unit, reading, constructing, pattern-matching, or structurally
  matching a `local` struct field is rejected — providing ML-style abstract
  data types with zero extra keywords.
- **Imports and acyclic graph:** Three forms (`import a.b;`, `import a.b as g;`,
  `import a.b.{x, T};` — **no wildcard imports**), valid in any scope. The
  import graph is strictly acyclic (verified linearly via Tarjan SCCs with
  canonical cycle reporting). Re-exporting requires an explicit definition
  (`f = b.f;`).
- **Four-tier resolution order:** (1) enclosing block scopes + block imports,
  (2) unit top-level (incl. `local`), (3) top-level selective imports, (4)
  manifest `prelude` unit. Ambiguous selective imports are rejected at use
  sites (never ranked by import order). Function overload sets merge across
  tiers (2)–(4): disjoint arrow domains compose freely across units, while
  overlapping incomparable arrows are rejected (repaired by qualified call).
- **Content-address pinning (`@hash` and `zed.pins`):**
  1. **Unit `@hash`:** The build writes `import geometry.shapes @hash("...");`
     hashing exported declarations (immune to comments, formatting, and local
     binders; sensitive to exported names, fields, and public callable
     parameter names). Re-pinning reports
     interface/port diffs and executes the old unit's `test` tables against the
     new exports.
  2. **Compile-time `buildFile(path)` pins:** Files read at compile time
     (relative path staying inside package root, decoded via standard codec
     layers `via`) pin the file hash alongside every elaborated type and
     computed top-level value in `zed.pins`.
  3. **Dependency `bytes` pins:** Every dependency package gets a framed
     BLAKE3-256 hash (`bytes <hex> <pkg>`) over every file and symlink target
     under its root, verified **before lexing** (`O(b + f log f)`). If a
     compiler upgrade changes `@hash` canonical rules while `bytes` matches,
     `zedc` auto-repins `@hash` with a diagnostic report; if `bytes` differs,
     the build halts immediately before parsing.

---

## 6.12 Linear Port-Token Threading Across Nested Control Flow (ZED-024)

Every side-effecting port operation (`m.stdout <- v`, `m.stderr <- v`, `emit`, and capability port calls)
elaborates in RVSDG ZIR into a `PortCall` that consumes the active linear `ZirType::State(port)` token for
its current region and produces a fresh linear token. To prevent nested writes inside `loop { ... }` from
being silently dropped or disconnected from the enclosing capability stream, elaboration enforces five
invariants across arbitrarily nested `match`, `if`/`else`, short-circuit blocks, and `loop` bodies:

1. **Activity & backward liveness (`lower_gen_branch/deps_active.zed`, `deps.zed`):** Inside non-break-only
   generation branch trees, `Stmt::Push` and `Stmt::Emit` statements are always marked active and live;
   backward dependency collection retains all identifier symbols referenced by their payload expression so
   branch-local bindings feeding nested `m.stdout <-` / `m.stderr <-` writes are never dead-eliminated.
2. **Branch-region inheritance (`inherit_parent_port_states`):** Whenever a `GammaBranch` region is opened
   inside a `loop` body—for `if`/`else` (`handle_gen_if_cond_impl`), `match` arm hit/miss decision chains
   (`enter_match_arm_body`), break short-circuit blocks (`open_block_short_circuit`), or checkpoint
   barriers (`open_simple_barrier_regions`)—every active `(parent, port)` token in `port_states` is copied
   into the child region before lowering its body.
3. **Multi-output `Gamma` port joins (`emit_multi_gamma_with_ports`):** When closing any `if`/`else` or
   `match` arm `Gamma` inside a `loop` body, every port whose token changed in at least one branch region
   is appended to all branch region result lists (carrying forward the parent token on untouched branches),
   declared with `EdgeFact::typed(#state(port))` on the `Gamma` outputs, and written back into
   `port_states` on the enclosing parent region via `store_region_port_outs`.
4. **Iterative `match` decision chains (`lower_gen_branch/match_tree.zed`, `lower_gen_parse.zed`):**
   `match` expressions containing `break;`, primed state updates, or port pushes inside a `loop` are
   lowered iteratively as nested binary `(br_miss, br_hit)` `Gamma` frames, unwinding innermost-to-outermost
   through `emit_multi_gamma_with_ports` so every arm's updated port token joins cleanly into the enclosing
   region and loop backedge PHI.
5. **Loop `Theta` backedge PHI & post-loop restoration (`lower_gen_finish.zed`):** `finish_all_primed_updates`
   appends the final `st.cur_reg` tokens for `st.port_syms` onto the `ThetaBody` result vector and, after
   emitting the `Theta` node into `st.parent`, restores the `Theta` output port tokens
   (`outs[1 + st.primed_vals.len ..]`) into `port_states` on `st.parent` so subsequent statements after the
   loop (e.g., `m.stdout <- "AFTER:${n}
"`) consume the exact post-loop linear port token.

---

## Cross-References

- Kernel `port` generator, `T-Port`, Law 23, and pure-region context:
  [Chapter 1: Kernel Calculus](./01-kernel-calculus.md)
- `Signal` closed atom union and failure bubbling:
  [Chapter 2: Values, Equality & Failure](./02-values-and-equality.md)
- Composable byte/text/format codecs (`via` and `then`):
  [Section 3.8](./03-collections-and-remapping-part2.md#38-layered-codecs-via-and-then)
- Streams, hierarchical wave stamps, and DBSP incremental execution:
  [Chapter 5: Streams, Waves & DBSP](./05-streams-waves-and-dbsp.md)
- FFI memory ownership, releases, and security taint tracking:
  [Part V: FFI & Interoperability](../05-compilation-and-runtime/06-ffi-and-interoperability.md)
