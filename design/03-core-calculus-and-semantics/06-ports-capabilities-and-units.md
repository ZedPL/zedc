# 6. Ports, Capabilities, Stores, and Compilation Units

This chapter specifies Zed's boundary to the outside world: port purity and determinism, push vs pull ports, `IoReason`, filesystem and process semantics, `main` resource limits and signal takeover, commutation and seeded PRNG rules, logging, stored collections and schema agreement, bounded queues and overflow policies, and compilation units with content-address pinning and capability grants.

---

## 6.1 Ports, Purity, Commit Strength, and the Determinism Contract

**Normative.** **Ports are the only outside world.** Purity in Zed is structural: no hidden ambient state exists, and every interaction with external state — standard I/O, files, clocks, OS entropy, sockets, child processes, databases, foreign libraries, and `log` pushes — is a `port` operation. Every value read from an input port carries the prelude taint `#untrusted`.

### Implicit External-Effect Facts (`readsExternal` and `writesExternal`)

**Normative.** The type checker automatically infers two transitive external-effect facts on every expression, block, function, method, and closure — requiring zero user annotations and exposed as compiler-inferred implicit facts (`::readsExternal` and `::writesExternal`):

- **`readsExternal`:** `true` iff the expression/callable directly reads from an external push or pull port (`m.stdin`, `main::files[p]`, `fs::dir[p]`, `m.env`, `main::args`, `now()`, `monotonic_ns_fast()`, `wallTime()`, `systemZone()`, `randomBytes(n)`, `Random.system()`, `clock(...)`, `listen(...)`, `connect(...)`, store reads, foreign calls) OR transitively calls code carrying `readsExternal`.
- **`readsOrderDependentExternal` (refining `readsExternal` for concurrent evaluation and `&&&` / `|||`):** `readsExternal` is refined into **order-independent external reads** (`orderIndependentRead`: `#all` read-only ports such as process-immutable `main::args` and snapshot `m.env`, stateless OS entropy `randomBytes(n)` / `Random.system()` seeding, and read-only ports/foreign functions explicitly declared `with orderIndependent()` / `commutes(#interchangeable)` **excluding** clocks) versus **order-dependent external reads** (`readsOrderDependentExternal`: stateful streams `m.stdin`, sockets, child `stdout`/`stderr`, clocks `now()`/`monotonic_ns_fast()`/`wallTime()`/`systemZone()`/`clock(...)`, mutable `main::files`/`fs::dir`/`store` reads, and unannotated `@foreign` reads).
- **Unified Concurrent External-Effect Ordering Discipline (Normative — ALL Operators, Calls, Constructors & Blocks):** Because Zed evaluates expressions and statements in **data-dependency (lazy/pull) order** and is free to evaluate unordered sibling operands in parallel — across **any** multi-operand operator (`x + y`, `a * b`, `a == b`, `a ++ b`), call (`f(x, y)`), constructor (`(x, y)`, `{ a: x, b: y }`, `[x, y]`), or independent block bindings (`x = readPort(); y = readPort(); z = x + y;`) — the checker traces the full **unforced backward demand cone** $`\text{DemandCone}(P_i)`$ of every sibling path (`O(V + E)` memoized over the region's data-dependency + `@after` DAG):
  1. **General concurrent paths (`E_CONCURRENT_EXTERNAL_EFFECT`):** Two unordered sibling paths $`P_i, P_j`$ (no transitive data dependency or `@after(...)` edge ordering one before the other) **MUST NOT** both reach `writesExternal`, **MUST NOT** both reach `readsOrderDependentExternal`, and **MUST NOT** pair `writesExternal` against `readsOrderDependentExternal` (unless every pair of accesses is statically proved to commute under §6.6, e.g. `#all`, `#keypath` stream pushes in a block, or `#distinctKeys` with proved-distinct keys). In particular, `x = readPort(); y = readPort(); z = x + y;` is **statically rejected** even though the reads were hoisted to earlier lines, because lazy/pull evaluation leaves `x` and `y` unordered across `+`; sequencing `y = @after(x) readPort();` establishes a strict order `x ≺ y` and makes `z = x + y;` valid (since `+` never cancels an operand). The diagnostic **MUST** explain that concurrent operands may execute in race-dependent order causing unpredictable side effects or indeterminate downstream behavior, render both demand traces, and offer `@after(...)` sequencing.
  2. **Parallel temporal short-circuit (`&&&` / `|||`: `E_PAR_BOOL_WRITES_EXTERNAL`, `E_PAR_BOOL_ORDER_DEPENDENT_READ`):** Because `&&&` and `|||` additionally **cancel** sibling tasks in time when another branch short-circuits, **no** unforced node in $`\text{DemandCone}(e_i)`$ of **any** single operand `e_i` may carry `writesExternal` or `readsOrderDependentExternal` — stopping backward demand tracing only at strict pre-evaluation boundaries (strict function/wave inputs or an explicit `@after(...)` barrier on the `&&&`/`|||` expression itself, e.g., `@after(y) (f(x) &&& f(y))`). Diagnostics explain both the race hazard and the mid-flight cancellation hazard, render the demand trace chain, and offer sequential `&&`/`||` or explicit `@after(...)` pre-forcing.
  3. **Post-specialization check:** Both rules run after `CompileDag` specialization quiescence ([Part V, 02 §2.10](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md#210-call-site-polyvariant-specialization-canonical-post-fold-deduplication-and-quiescent-fact-wave-propagation)), so dead branches pruned at a call site (`maybeLog(false)`) never trigger false rejections.
- **`writesExternal`:** `true` iff the expression/callable directly writes to or mutates external state via a port (`p <- e;`, `m.stdout <- ...`, `m.stderr <- ...`, `log <- ...`, `fs[p] <- ...`, `fs::dir[p] <- ...`, store writes/commits/rollbacks, `spawn`/`run`, `connect`/`listen` external resource creation, non-pure `@foreign` calls) OR transitively calls code carrying `writesExternal`.
- **Transitive call-graph & higher-order inheritance (`O(V + E)`):** Computed as a monotone least fixpoint over call-graph SCCs (Tarjan SCC). Function and closure types propagate their inferred `(readsExternal, writesExternal)` summary to callers; pure higher-order combinators (`map`, `where`, `foldl`, etc.) inherit the effect summary of their supplied function arguments.
- **Path-sensitive dead-branch exclusion & call-site polyvariant specialization:** `readsExternal` and `writesExternal` **never** propagate across control-flow boundaries statically proved unreachable (via compile-time constants, occurrence/domain narrowing, or `GuardSelect` dead-arm pruning inside `CompileDag`; see [Interleaved Check–PE DAG §2.5 & §2.10](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md#210-call-site-polyvariant-specialization-canonical-post-fold-deduplication-and-quiescent-fact-wave-propagation)). Effect summaries are evaluated **per specialized call site** once upstream partial evaluation and transitive call-graph specialization reach quiescence:
  <pre><code>maybeLog(debug: <b>bool</b>, msg: <b>Utf8String</b>) {
    <b>if</b> debug {
        m.stdout &lt;- msg;
    }
}

pureCaller() -&gt; <b>int</b> {
    <i>// Specialized `maybeLog[false]` prunes the write arm: !writesExternal!</i>
    maybeLog(<b>false</b>, "ignored");
    42
}

ioCaller(m: <b>MainArgs</b>) {
    <i>// Specialized `maybeLog[true]` keeps the write arm: writesExternal!</i>
    maybeLog(<b>true</b>, "started");
}</code></pre>
  Two call sites whose specializations fold to the same control flow and residual code share a single deduplicated `CanonicalSpecId` via post-fold α-invariant hashing (`CanonicalSpecHash`), with zero duplicated codegen. Inside `@cryptosafe`, branches conditioned on secret values execute branchlessly via `ctselect` and are excluded only when the condition is a non-secret compile-time constant.
- **Unification with purity and dead-block rejection:** A callable, specialization, or region is structurally **pure** iff `!readsExternal && !writesExternal`. A functionally empty (Form 0) block outside enclosing-loop/stream state/control effects (`break;`, `emit`, `x' =`, `x*.m()`) **MUST** carry `writesExternal` (`readsExternal` alone does not suffice) or it is statically rejected (`E_DEAD_EFFECTLESS_BLOCK`; see [Values and Equality — Blocks](./02-values-and-equality.md#blocks-exposed-bindings-local-masking-and-return)). When `GuardSelect` or call-site specialization prunes an effectful branch of a well-formed conditional (`if (DEBUG) { m.stdout <- msg; }` or `maybeLog(false)`), the specialized site elides cleanly to a pure no-op (`!writesExternal`) without falsely rejecting the well-formed conditional or callee as `E_DEAD_EFFECTLESS_BLOCK`.

### Commit Strength and Acknowledgments

Output ports declare their durability and atomicity along two capability axes:

- **`#transactional`:** Wave-atomic batches — a failed wave is completely hidden from external observers.
- **`#idempotent(key)`:** Per-key writes are retry-safe, but a crash between distinct keys in one wave may expose a partial batch.
- **`#raw`:** At-least-once streaming sinks (terminals, sockets, `stderr`) where an emitted prefix cannot be retracted.

Every push `out <- v` evaluates to an **acknowledgment** (`K -> #ok |
#ioError(...)`, plus `#timeout` when the port declares `@timeout(d)` and `#full`
under `#full` overflow policy). Binding `ack = out <- v;` lets the program inspect the result; an **unread** failing acknowledgment bubbles out of its enclosing block as that block's value (choosing the first failure in keypath order if several fail), unless the port declares `with failure(#abortWave)`. An unhandled failure reaching `main` aborts the wave without committing and exits with status `1`. `@after(a)` uses `a`, so if `a` fails, the dependent statement skips its port operation and propagates `a`'s failure.

### Determinism Contract

**Normative.** Zed programs are **internally deterministic**: given fixed inputs (including wave-stamped push-port arrivals and recorded pull-port answers), every execution produces identical outputs and observable structure at any core count. Nondeterminism is confined strictly to an enumerated list:

1. Arrival order at push ports (made explicit by wave stamps, including timeout races, coalescing, `::batches` boundaries, overflow drops, and `#late` audio blocks).
2. Output interleaving at ports explicitly declaring `with order(#wave)` or `with order(#arrival)`.
3. Ordering between operations on the same underlying file reached through two different filesystem paths (e.g., via symbolic links).
4. Order and overlap of unordered `spawn`/`run` child starts and external changes those processes make.
5. Which call receives which answer on a foreign library explicitly declared `with commutes(#interchangeable)` (each answer is recorded under its call's keypath for exact `zedc replay`).
6. Resource exhaustion (OOM or limit races).
7. Explicitly declared `unordered` reductions.
8. Absorbing-Boolean versus unhandled-failure-atom winner order in parallel temporal short-circuit expressions (`&&&` / `|||`) when one or more operands carry unhandled loose failure atoms (failure-free `bool` operands have zero nondeterminism).

As-observed log lines sit outside program values. `@assume` waivers bypass a proof obligation and forfeit cross-build guarantees if false; NaN payloads are canonicalized, and there is no undefined behavior anywhere in Zed outside false foreign-code assertions.

---

## 6.2 Push Ports, Pull Ports, and `IoReason`

**Normative.** Every input port is either a **push port** or a **pull port**, determined solely by its type:

- **Push port (`Stream(T)`):** Entries arrive from outside (`m.stdin`, `m.signals`, socket `input`, `listen(addr)`, child `p.stdout`/`p.stderr`, `clock(period:)`, input devices, datagram sockets). Each arriving entry starts a wave with the next outermost wave coordinate; nested streams nest wave coordinates. Event classes (`priority`, `coalesce`, `cancel`) and non-pausing overflow policies apply **only** to push ports.
- **Pull port (any non-`Stream` port):** Queried on demand by the program (`main::files`, `m.env`, `main::args`, store lookups, foreign calls, `randomBytes(n)`, `now()`, `wallTime()`, `systemZone()`). Pull ports start no wave; reads run inside the demanding wave and are recorded by keypath for replay.

### Prelude Port Constructors and Last-Use Release

Ports other than `main`'s fields and top-level stores/peers are opened by prelude constructors and released automatically at their last use (the same ownership rule as foreign `with release(f)` handles):

| Constructor | Result | Last-Use Action | Grant Kind |
|---|---|---|---|
| `now()` | `Instant` (`CLOCK_BOOTTIME` vDSO) | None | `port(Clock)` |
| `monotonic_ns_fast()` | `int[0..]` (low-overhead monotonic ns; `Timer` / `#monoTimerFast`, distinct from wall clock) | None | `port(Clock)` |
| `wallTime()` | Calendar `Timestamp` (`CLOCK_REALTIME`) | None | `port(Clock)` |
| `systemZone()` | `Zone \| #notFound` | None | `port(Clock)` |
| `clock(period: d)` | `Stream(Instant)` | Stops timer | `port(Clock)` |
| `randomBytes(n)` (`n` in `B`) | `Bytes \| #ioError` (OS entropy) | None | `port(Random)` |
| `Random.system()` | `CryptoRandom \| #insufficientEntropy \| #entropyHealthFailed` (ChaCha20 CSPRNG + NIST SP 800-90B monitor) | None | `port(Random)` |
| `Random.from_seed(seed)` | Immutable value-threaded Xoshiro256++ `Random` (`#seededPrng`, with `split()`) | None | None needed |
| `seededRandom(seed: s)` | Keypath-keyed PRNG (`r.bytes`, `r.below`) | None | None needed |
| `spawn(argv)` / `run(argv)` | `Process` / `{ stdout, stderr, status }` | Stops & reaps child | `port(Process)` |
| `connect(address)` | `{ input: Stream(u8), output: Stream(u8) }` | Closes socket | `port(Socket)` |
| `listen(address)` | `Stream({ input, output })` | Closes listener | `port(Socket)` |
| `netTcpListen(addr)` / `netTcpConnect(addr)` / `netTcpAccept(fd)` | `int \| #permissionDenied \| #ioError \| #timeout` (`netTcpAccept` also `\| #notFound`) | Explicit `netClose(fd)` (`SOCK_CLOEXEC`) | `port(Socket)` (`#net`) |
| `netTcpSend(fd, s)` / `netTcpRecv(fd, max)` / `netTcpSendBytes` / `netTcpRecvBytes` / `netTcpShutdown` | `int` / `Utf8String` / `Bytes` / `#ok` `\| #notFound \| #permissionDenied \| ...` | Socket remains open until `netClose(fd)` | `port(Socket)` (`#net`) |
| `netUdpBind(addr)` / `netUdpSendTo` / `netUdpRecvFrom` / `netUdpSendToBytes` / `netUdpRecvFromBytes` | `int` / `(Utf8String, Utf8String)` / `(Utf8String, Bytes)` `\| ...` | Explicit `netClose(fd)` (`SOCK_CLOEXEC`) | `port(Socket)` (`#net`) |
| `netUnixListen(path)` / `netUnixConnect(path)` / `netUnixAccept(fd)` | `int \| #permissionDenied \| #ioError \| #timeout` (`netUnixAccept` also `\| #notFound`) | Explicit `netClose(fd)` (`AF_UNIX`) | `port(Socket)` (`#net`) |
| `netLocalAddr(fd)` / `netPeerAddr(fd)` / `netSet*` / `netPoll(fd, ev, ms)` / `netClose(fd)` | `Utf8String` / `#ok` / `int` `\| #notFound \| #permissionDenied \| #ioError \| #timeout` | `netClose(fd)` releases OS descriptor | `port(Socket)` (`#net`) |
| `dns_resolve_host(host)` / `dns_resolve_host_all(host)` / `dns_resolve_reverse(ip)` | `#ok(Utf8String)` / `#ok([Utf8String])` `\| #err(DnsResolveErr)` | Closes transient UDP/TCP resolver socket before return | `port(Socket)` (`#net`) |
| `readLine()` | `Utf8String \| () \| #permissionDenied \| #invalidUtf8 \| #ioError \| #timeout` | None (`()` on EOF) | `stdio` |

### Live Multi-OS TCP/UDP/Unix Socket Ports and Pure-Zed DNS Resolution (`PortCaps = [#net]` / `port(Socket)`)

**Normative.** Live incoming and outgoing network I/O is capability-gated behind `port(Socket)` in `zed.manifest` (canonicalized from short alias `net`) and module-level `PortCaps = [#net];` (also accepting `#socket`, `"net"`, `"socket"`, `"port(Socket)"`, `"all"`, or `net: true` in `zed/selfhost/stage1_driver/lower_chunks_net.zed::mod_port_caps_allows_net`). Every socket builtin carries `readsExternal` / `writesExternal` (`commutes(#none)` by default) and fails closed at compile time to `#permissionDenied` with zero external runtime calls whenever the owning unit omits the network capability grant.

1. **25 Capability-Gated Surface Socket Builtins (`zed/selfhost/stage1_driver/lower_builtins_table.zed`, `zed/selfhost/resolve/grants_caps_base.zed`):**
   - **Incoming & outgoing TCP streams (`s1_gap_net.zed`):** `netTcpListen(addr)` (`SO_REUSEADDR`, `SOCK_CLOEXEC`, backlog `128`), `netTcpConnect(addr)` (IPv4 `host:port` and IPv6 `[addr]:port`), `netTcpAccept(fd)` (`accept4(..., SOCK_CLOEXEC)`), `netTcpSend(fd, text)` (`MSG_NOSIGNAL` full-write loop), `netTcpRecv(fd, max_bytes)` (UTF-8 validated, `""` on EOF, `#invalidUtf8` on malformed bytes, `#limitExceeded` on invalid cap), `netTcpSendBytes(fd, bytes)`, `netTcpRecvBytes(fd, max_bytes)` (lossless binary `Bytes`), and `netTcpShutdown(fd, how)` (`0` read, `1` write, `2` both).
   - **Connectionless UDP datagrams (`s1_gap_net_dgram.zed`):** `netUdpBind(addr)`, `netUdpSendTo(fd, addr, text)`, `netUdpRecvFrom(fd, max_bytes)` returning `(peer_addr, body)`, `netUdpSendToBytes(fd, addr, bytes)`, and `netUdpRecvFromBytes(fd, max_bytes)` returning `(peer_addr, payload)`.
   - **Local `AF_UNIX` stream sockets (`s1_gap_net_dgram.zed`):** `netUnixListen(path)`, `netUnixConnect(path)`, and `netUnixAccept(fd)`.
   - **Introspection, options, readiness polling, and teardown (`s1_gap_net.zed`):** `netLocalAddr(fd)`, `netPeerAddr(fd)`, `netSetReadTimeout(fd, timeout_ms)`, `netSetWriteTimeout(fd, timeout_ms)`, `netSetNodelay(fd, enable)`, `netSetKeepalive(fd, enable)`, `netSetNonblocking(fd, enable)`, `netPoll(fd, events, timeout_ms)` (`POLLIN = 1`, `POLLOUT = 4`, `POLLERR = 8`, `POLLHUP = 16`, `POLLNVAL = 32`), and `netClose(fd)`.
2. **Multi-OS Zero-C-Shim Socket Substrate (`zed/prelude/rt_os/`):**
   - **Linux (`os_net_linux.zed`):** Direct `__rt_syscall6` for `x86_64` (`socket = 41`, `connect = 42`, `accept4 = 288`, `poll = 7`) and `asm-generic` `aarch64`/`riscv64` (`socket = 198`, `connect = 203`, `accept4 = 242`, `ppoll = 73`) with `EINTR` automatic retry and zero `libc`.
   - **macOS (`os_net_macos.zed`):** Darwin BSD ABI over `/usr/lib/libSystem.B.dylib` (`sin_len = 16`, `sin6_len = 28`, `AF_INET6 = 30`, `SO_NOSIGPIPE = 0x1022`, `SOL_SOCKET = 0xffff`).
   - **Windows (`os_net_windows.zed`):** Winsock2 `ws2_32.dll` ABI with refcounted `WsaLifecycle` (`WSAStartup`/`WSACleanup`), `AF_INET6 = 23`, 16-byte `WSAPOLLFD` / `WSAPoll` event-bit translation, and `WSAGetLastError` mapping.
   - **WASI (`os_net_wasi.zed`):** `wasi_snapshot_preview1` (`sock_accept`, `sock_recv`, `sock_send`, `sock_shutdown`, `fd_close`, `poll_oneoff`) and WASI Preview 2 (`wasi:sockets/tcp@0.2.0`, `wasi:sockets/udp@0.2.0`, `wasi:sockets/instance-network@0.2.0`, `wasi:io/poll@0.2.0`).
3. **Pure-Zed RFC-1035 DNS Resolution (Zero `libc` `getaddrinfo`):**
   - **Pure-Zed OS resolver (`zed/prelude/rt_os/os_net_dns{,_sys,_wire}.zed`):** Exposes `dns_resolve_host`, `dns_resolve_host_all`, `dns_resolve_reverse`, `dns_resolve_with_config`, `dns_resolve_reverse_with_config`, `dns_parse_hosts`, `dns_parse_resolv_conf`, `dns_expand_search`, `dns_query_server`, `dns_parse_host_port`, `dns_canonical_ip`, and `dns_reverse_name`, plus cross-OS `getaddrinfo` ABI codecs (`dns_addrinfo_encode`, `dns_addrinfo_decode`, `dns_gai_symbol`).
   - **Pure-RT C-ABI exports (`zed/prelude/rt_exports_s1_gap/s1_gap_net_dns{,_sys,_wire}.zed`):** Exports `s1_net_resolve_host`, `s1_net_resolve_host_all`, `s1_net_resolve_reverse`, `s1_net_resolve_reverse_word`, and `s1_net_parse_host_port` into `libzed_rt_pure_full.a` with zero `getaddrinfo`/`getnameinfo`/`gethostbyname` references.
   - **Deterministic lookup pipeline & safety:** Resolves in strict order: (1) IPv4 and RFC 5952 IPv6 literal canonicalization fast-path, (2) `/etc/hosts` lookup (overridable via `ZED_DNS_HOSTS_FILE`), (3) `localhost` / `localhost.localdomain` fast-path (`["127.0.0.1", "::1"]`), and (4) `/etc/resolv.conf` (`nameserver`, `search`, `domain`, `options ndots/timeout/attempts`; overridable via `ZED_DNS_RESOLV_CONF`, `ZED_DNS_PORT`, `ZED_DNS_TIMEOUT_MS`) issuing RFC 1035 UDP `A` + `AAAA` queries with bounded 8-hop `CNAME` chasing, automatic `TC=1` 2-byte length-prefixed TCP fallback, reverse `in-addr.arpa`/`ip6.arpa` `PTR` lookup, and fail-closed compression-pointer loop rejection (`#pointerLoop` / `#malformedPacket`).

<pre><code><i>// Capability-gated loopback TCP + UDP round-trip using pure-Zed socket builtins.</i>
PortCaps = [<b>#net</b>];

tcp_echo_once() -&gt; <b>Utf8String</b> | <b>#permissionDenied</b> | <b>#ioError</b> | <b>#timeout</b> | <b>#notFound</b> {
    lfd = netTcpListen("127.0.0.1:0");
    addr = netLocalAddr(lfd);
    cfd = netTcpConnect(addr);
    _ev = netPoll(lfd, 1, 2000);
    sfd = netTcpAccept(lfd);
    _sent = netTcpSend(cfd, "ping");
    got = netTcpRecv(sfd, 64) <b>else</b> <b>#limitExceeded</b> -&gt; <b><i>@sentinel</i></b> "", <b>#invalidUtf8</b> -&gt; <b><i>@sentinel</i></b> "";
    _c1 = netClose(sfd);
    _c2 = netClose(cfd);
    _c3 = netClose(lfd);
    got
}</code></pre>
| `readStdinBytes(limit)` | `Bytes \| #permissionDenied \| #invalidLimit \| #ioError \| #timeout` | None (`limit >= 0` raw byte cap) | `stdio` |
| `readFile(path)` / `writeFile(path, text)` | `Utf8String \| #notFound \| ...` / `() \| #permissionDenied \| ...` | Closes FD before return (`PortCaps` path-checked) | `port(Files)` (`fs`) |
| `readBytes(path)` / `readFileBytes(path)` | `Bytes \| #notFound \| #permissionDenied \| #ioError \| #timeout` | Closes FD before return (raw binary, zero UTF-8 transcoding) | `port(Files)` (`fs`) |
| `writeBytes(path, data)` / `writeFileBytes(path, data)` | `() \| #permissionDenied \| #ioError \| #timeout` | Closes FD before return (raw binary `Bytes`) | `port(Files)` (`fs`) |
| `fileExists(path)` / `readDir(path)` | `bool \| ...` / `[Utf8String] \| #notFound \| ...` | Closes dir FD (`readDir` sorted canonically) | `port(Files)` (`fs`) |
| `pmu_open()` | `int[1..] \| #pmuUnavailable` | Closes PMU FD on `RtContext` drop | `port(Pmu)` (`pmu`, `bench`) |
| `pmu_start(h)` | `() \| #pmuUnavailable` | None (`O(1)`, zero-alloc) | `port(Pmu)` (`pmu`, `bench`) |
| `pmu_stop_read(h)` | `int[0..] \| #pmuUnavailable \| #pmuMultiplexed` | None (fails closed on multiplexing) | `port(Pmu)` (`pmu`, `bench`) |
| `pmu_close(h)` | `() \| #pmuUnavailable` | Idempotent handle close | `port(Pmu)` (`pmu`, `bench`) |
| `heap_alloc_bytes()` | `int[0..] \| #pmuUnavailable` | None (cumulative `RtHeap` bytes) | `port(Pmu)` (`pmu`, `bench`) |
| `heap_live_objects()` | `int[0..] \| #pmuUnavailable` | None (current live RC objects) | `port(Pmu)` (`pmu`, `bench`) |

### Capability-Gated Hardware PMU / Bench Port (`port(Pmu)`)

**Normative.** Pure-Zed scaling benchmarks (`zedc bench` and `zedc test --bench [--require-pmu]`) measure hardware retired-instruction counts and exact `RtHeap` allocation counts through the six capability-gated `port(Pmu)` primitives above (`zed/selfhost/rt/pmu_port.zed`, `zed/selfhost/check/prelude_seed.zed`; manifest aliases `pmu` and `bench` canonicalize to `port(Pmu)` in `zed/selfhost/resolve/manifest.zed::Capability::canonical`):

1. **Strict purity and `@cryptosafe` isolation:** Every `port(Pmu)` call carries `readsExternal`/`writesExternal` (with `pmu_close` carrying `idempotentWrite: true`) and is **statically rejected** inside `@pure`, `@cryptosafe`, or pure SCCs (`zed/selfhost/check/order_facet/scc_policy.zed`), ensuring user application code never observes ambient microarchitectural counters without an explicit `port(Pmu)` grant.
2. **Linux `perf_event_open` & fail-closed multiplexing guard:** `pmu_open()` opens a hardware retired-instructions counter (`PERF_TYPE_HARDWARE` / `PERF_COUNT_HW_INSTRUCTIONS`, `exclude_kernel = 1`, `exclude_hv = 1`, `PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING`) behind a generational handle slot owned by `RtContext::pmu` (bounded at `MAX_OPEN_PMU_HANDLES = 64`; all open FDs close automatically on `RtContext` drop). `pmu_stop_read(h)` fails closed with `#pmuMultiplexed` whenever `time_running == 0 || time_running != time_enabled`, and any missing capability, invalid handle, or unsupported host returns `#pmuUnavailable`.
3. **Deterministic replay & testing:** `ScriptedPmuPlan` provides a deterministic test double feeding exact scripted readings, `#pmuUnavailable`, or `#pmuMultiplexed` outcomes for `zed-kernel`, JIT, and replay verification without requiring kernel PMU permissions.

### Canonical `IoReason` Atom Family

Every port I/O failure carries `#ioError(op: Utf8String, path: Utf8String, why: IoReason, text: Utf8String)` with closed prelude union:

<pre><code><b>type</b> IoReason = <b>#notFound</b>
    | <b>#notAFile</b>
    | <b>#notADirectory</b>
    | <b>#denied</b>
    | <b>#exists</b>
    | <b>#busy</b>
    | <b>#noSpace</b>
    | <b>#limit</b>
    | <b>#tooLarge</b>
    | <b>#badName</b>
    | <b>#notExecutable</b>
    | <b>#refused</b>
    | <b>#unreachable</b>
    | <b>#lost</b>
    | <b>#deviceError</b>
    | <b>#unsupported</b>
    | <b>#other</b>(code: <b>int</b>);</code></pre>

- **Retryable by `retry`:** `#busy`, `#limit`, `#refused`, `#unreachable`, `#lost`. All other reasons are non-transient and not retried automatically.
- **No `#interrupted`:** The OS layer automatically retries `EINTR`-interrupted syscalls (never repeating `close`) and surfaces deadline cancellation as `#timeout`; `EINTR` or `EBADF`/`EFAULT` leaking out is an internal runtime fault.
- **Durability and close failures:** `#ok` from a file write guarantees the OS accepted all bytes and `close` succeeded (late NFS `ENOSPC`/`EIO` on `close` surfaces as the write's `#ioError`, never `#ok`). `main::files with durable()` adds `fsync` on file and parent directory before `#ok`. At program exit, the runtime flushes and closes `stdout` (fd 1) then `stderr` (fd 2): a close failure on `stdout` reports to `stderr` and turns exit status `0` into `1` (preserving any nonzero status from `main`).

---

## 6.3 Filesystem Operations (`main::files`, `fs::dir`, `#delete`)

**Normative.** `main::files` has type `Files = Path ->? Utf8String | #ioError` (yielding `Utf8String | #ioError | #notFound | #badEncoding` through `utf8Text()`), with raw byte view `fs::bytes[path] : Bytes | #ioError | #notFound`.

- **Directory listing (`fs::dir[path]`):** Returns `(Utf8String -> FileKind) | #ioError | #notFound` where `type FileKind = #file | #dir | #link | #other;` (`fs::bytes::dir[path]` keys by `U8String` for non-UTF-8 filenames).
  - Always reads the directory once per wave and **sorts entries deterministically in UTF-8 / code-point order** (`O(n log n)`), never exposing raw OS `readdir` order; excludes `.` and `..`; never follows symlinks (`AT_SYMLINK_NOFOLLOW`). Invalid UTF-8 names fail `fs::dir` with `#ioError(why: #badName)` (escaped in `text`).
- **Directory mutations (`fs::dir[path] <- DirEdit`):** `type DirEdit = #create | #createParents | #remove | #removeTree;`.
  - Never follows a symlink at the final path component. `#removeTree` walks using descriptor-relative `openat(..., O_NOFOLLOW | O_DIRECTORY)` and `unlinkat` (Windows handle with `FILE_FLAG_OPEN_REPARSE_POINT`), preventing symlink-replacement TOCTOU races; fails `#notFound` if missing.
  - Ordered against operations on `path`, paths under `path`, and parent `fs::dir` (requiring `@after` or data dependency).
- **Binary filesystem builtins (`fs.readBytes` / `fs.writeBytes`, `zed/selfhost/check/prelude_seed_ports.zed`, `zed/selfhost/rt/abi_ports.zed`):** Alongside UTF-8 `readFile`/`writeFile` and the `fs::bytes[path]` view, the prelude port interface provides `readBytes(path)` / `readFileBytes(path)` (returning `Bytes | #notFound | #permissionDenied | #ioError | #timeout` via `OP_FS_READ_BYTES` / `zed_rt_port_file_read_bytes`) and `writeBytes(path, data)` / `writeFileBytes(path, data)` (returning `() | #permissionDenied | #ioError | #timeout` via `OP_FS_WRITE_BYTES` / `zed_rt_port_file_write_bytes`), enabling lossless ELF, object, archive, and wire-format I/O without UTF-8 transcoding. Both reuse `PortCaps.read_paths` / `PortCaps.write_paths` (`--allow-read` / `--allow-write` on `zedc run`, `port(Files)` in `zed.manifest`), enforce `RtHeap` memory budgets on reads, and preserve 4-way differential parity (`zed-kernel` == JIT == standalone AOT ELF) and `ZEDRLOG3` replay fidelity.
- **File removal (`fs[path] <- #delete` / `fs::bytes[path] <- #delete`):** Removes a regular file or symlink (never its target; clears read-only attribute on Windows); returns `#notFound` if absent and `#notAFile` on a directory.

### Portable Unix-Structured Paths and Win32 Boundary Translation

**Normative.** Every path value inside Zed source code, port calls (`readFile`, `writeFile`, `readBytes`, `writeBytes`, `main::files`), manifest entries, and compiler diagnostics is **strictly Unix-structured** (`/` separators, never raw `\`, never NUL). On Windows hosts, the runtime OS boundary (`zed/selfhost/rt/win_path.zed`, in `zed/selfhost/rt/win_path.zed`) performs deterministic, fail-closed bidirectional translation between canonical Zed Unix paths and Win32 host paths (`unix_to_win32_path`, `win32_to_unix_path`, `unix_to_host_path`, `host_path_to_unix`):

| Zed Unix-Structured Path | Win32 Boundary Path | Notes |
|---|---|---|
| `/c/work/proj/app.zed` | `\\?\C:\work\proj\app.zed` | ASCII drive-letter root (`/<drive>` ↔ `\\?\<DRIVE>:\`), extended-length prefix bypasses 260-char `MAX_PATH`; Win32→Unix normalizes drive letter to lowercase (`C:\` → `/c`). |
| `//server/share/dir/a.zed` | `\\?\UNC\server\share\dir\a.zed` | UNC network share (`//<server>/<share>[/...]`, requires `>= 2` valid components; rejects `///...` and bare `//server`). |
| `src/main.zed` / `.` | `src\main.zed` / `.` | Relative paths convert `/` ↔ `\` while normalizing redundant `.` and empty segments. |

- **Fail-closed Win32 component validation (`#invalidPath(path)`):** Translation rejects empty paths, NUL bytes, raw `\` separators, `..` traversal components, rootless Unix absolute paths lacking a single ASCII drive letter (`/`, `/etc/passwd`, `/1/foo`), Win32-forbidden bytes (`< > : " / \ | ? *`, C0 bytes `< 0x20`, DEL `0x7F`), trailing `.` or ASCII space (preventing CVE-2024-43402 silent truncation), and case-insensitive reserved DOS device names checked before the first `.` after stripping trailing spaces (`CON`, `PRN`, `AUX`, `NUL`, `COM0..9`, `LPT0..9`, UTF-8 superscript `COM¹²³` / `LPT¹²³`, `CONIN$`, `CONOUT$`).
- **POSIX / macOS / WASI parity:** On Unix and WASI hosts, paths pass through `normalize_port_path` directly without separator translation, so portable Zed packages use identical `/`-delimited relative and `/<drive>/...` / `//server/share/...` path literals across all 7 targets.

---

## 6.4 `main` Entry Point, Resource Limits, and Signals

**Normative.** Every executable program starts at `main(m: MainArgs) -> int` (where `MainArgs` is a shadowable prelude structural record seeded in `zed/selfhost/check/prelude_seed.zed::make_main_args_type`):

<pre><code><b>struct</b> <b>MainArgs</b> {
    args: [<b>Utf8String</b>],
    stdin: [<b>Utf8String</b>],
    stdout: [<b>Utf8String</b>],
    stderr: [<b>Utf8String</b>],
    env: <b>Map</b>(<b>Utf8String</b>, <b>Utf8String</b>),
}</code></pre>

- **CLI arguments & raw UTF-8 stdio (`zed/selfhost/stage1_driver/{lower_rt_coll,lower_rt,lower_surface_ext,lower_box_ext,wasm_rt_embed_io}.zed`, pure-Zed Zero-C-Shim runtime `zed/prelude/rt_os/` & `libzed_rt_pure.a`):**
  - **Live in standalone AOT, WASI, and `zedc`:**
    - `m.args: [Utf8String]` lowers through `s1_main_args_get` (reading POSIX `argc`/`argv` via `s1_argv_get`, with `m.args[0]` = program name and `m.args[1..]` = user arguments, or the synthetic `args` slot from `s1_main_args_new` in tests; invalid UTF-8 releases partial allocations cleanly and exits with status `2`).
    - `m.stdin: [Utf8String]` lowers through `s1_main_stdin_get` and lazily reads & UTF-8-validates live process `stdin` (`fd 0` on native targets via `s1_stdin_lines`, WASI `fd_read` in `wasm_rt_embed_io.zed`), splitting on `\n` (stripping trailing `\r`), or returns the injected `stdin` lines from `s1_main_args_new` in unit tests. Like all fields of `MainArgs`, `m.stdin` carries no default taint facet (`m.stdout <- m.stdin.concat(" ");` is valid without taint annotations; programs opting into taint tracking explicitly tag `m.stdin with taint(#user)` as in `zed/corpus/20-taint.zed`).
    - `m.stdout <- out;` and `m.stderr <- err;` lower through `lower_rt.zed` / `lower_surface_ext.zed`: pushing a `Utf8String` writes raw UTF-8 bytes directly to `stdout`/`stderr` (`s1_stdout_write` / `s1_stderr_write`), while pushing `[Utf8String]` writes each line terminated by `\n` (`s1_port_push_lines`), flushing both streams cleanly before process exit.
  - **Reserved / push-only fields:** `m.env` (`Map(Utf8String, Utf8String)`) is reserved, and stdio writes flow through `m.stdout <-` / `m.stderr <-` push statements rather than reading the record's `stdout`/`stderr` fields directly.
- **Signature & exit-code mapping (`finish_aot_result`):** `main` may omit its parameter (`main()`) or `-> int`. Returned values map deterministically across `zed-kernel`, JIT, and standalone AOT ELF:
  - `Unit` (returning nothing) -> exit `0`;
  - `int` (`n`) -> exit `n` (portable process statuses lie in `0..=255`);
  - Unhandled failure atom (`#atom`) -> exit `1` (also reserved for `stdout`/`stderr` close failure);
  - Invalid UTF-8 `argv`, null `argv` slot, CLI usage failure, or runtime allocation/leak error -> exit `2`;
  - Stack overflow, OOM, or exceeded `main` resource limit -> reserved exit `3`.
- **`main` is never callable or a value:** Calls `main(...)` and value uses `g = main;` are rejected everywhere. Only `main::args` (`port(MainArgs)`) and `main::files` (`port(Files)`) are valid reads of `main` from nested functions.
- **Declarative `@opt` / `@positional` Struct Facets & `@cli` on `main`:** An executable may attach `@opt(...)` and `@positional` (or equivalent postfix `with opt(...)` / `with positional(...)`) directly to fields of an options struct `Opts`, and annotate `main(m: MainArgs, opts: Opts) -> int` with `@cli(prog: "...", summary: "...")` (or bare `@cli`). The static validator resolves `Opts` directly from `main`'s second parameter (`opts: Opts`), infers `takesArg` from non-`bool` types, extracts defaults from field `= expr` initializers, marks non-`bool` `@opt` fields lacking defaults as required, validates `requiredIf: [Opts.<field>::ref]` strictly against `@opt` fields of `Opts` (rejecting wrong-struct refs, `#atom`s, and strings), enforces `<= 1` `@positional` `[Utf8String]` collector, reserves `-h`/`--help`, and lowers a wrapper parsing `m.args` (with bundled short-flag stacking `-cstn`, `--`, refined `int[lo..=hi]` ranges, and calendar-validated `IsoDate`) into `Opts` before calling `main(m, opts)`.

### Resource Limits on `main`

`main` accepts the same process limit facts as child processes (written as annotations): `@limits(memory: b, cpu: d)`, `@timeout(d)`, and `@kill(#term, grace: d)` / `@kill(#kill)`.

- **`memory: b` (`b <= 2^64`):** Runtime counts all Zed allocations, stacks (explicit 8 MiB per worker thread plus fixed alternate signal stacks), and buffers, and sets `RLIMIT_DATA = b` on Linux (limiting virtual private writable reservations; read-only file maps and `PROT_NONE` excluded; children restore inherited `RLIMIT_DATA`/`RLIMIT_CPU`). Without `memory:`, a 1 GiB compile-time build limit checks statically known huge materializations. Under `--strict` with `memory: b`, the statically proved peak footprint plus fixed thread counts (`@require(@target(#cpu, cores: n))` and FFI `with concurrency(k)`) must fit within `b`.
- **`cpu: d` and `@timeout(d)`:** `cpu:` sets `RLIMIT_CPU` soft limit `d` (`SIGXCPU`) and hard limit `d + grace`; `@timeout(d)` is a wall-clock deadline including system suspends (`CLOCK_BOOTTIME`). Exceeding a limit runs all registered releases within the grace period and exits with status `3`.

### Signal Takeover (`with handles(...)`)

A program handling termination signals declares `main(m: MainArgs) -> int with handles(...)` listing one or more of `#sigint`, `#sigterm`, `#sighup` (each at most once; `SIGKILL`/`SIGSTOP` are rejected). Only then does `m.signals : Stream(S)` exist.

- **Second-signal safety rule:** The async-signal-safe handler sets an atomic unread flag via CAS and writes to an `O_NONBLOCK | O_CLOEXEC` self-pipe. If a second arrival of the same signal occurs while the first entry is still unread, the runtime executes the default stop (including releases) so a stuck program always responds to a second Ctrl-C. Signals ignored by the parent shell remain ignored.
- **Scoped/mockable `Signal` port doubles (`test with`):** The runtime port host (`MockPortHost` / `RtPortHost`) provides deterministic mockable `Signal` port doubles so `test with` suites can queue and inject POSIX-style signals (`#sigInt`, `#sigTerm`, `#sigHup`, `#sigUsr1`, `#sigPipe`) without sending live OS signals — deterministically verifying graceful shutdown, `CancelGroup` cancellation propagation, and zero leaked objects or handles (`live_objects() == 0 && open_resources() == 0`).
- **`EINTR`-safe absolute `CLOCK_MONOTONIC` deadlines:** Every runtime wait, poll, sleep, channel, process, and network timeout loop anchors to an absolute `CLOCK_MONOTONIC` deadline and recomputes remaining duration across `EINTR` or spurious wakeups rather than resetting the timeout.

---

## 6.5 Processes (`spawn`, `run`) and the Portable OS Layer

**Normative.** `spawn(argv)` starts a child process directly without a shell (`argv[0]` resolved via `PATH` when lacking `/`); `run(argv)` runs to completion returning `{ stdout, stderr, status }`.

- **Views & status:** `p.stdin`, `p.stdout`, `p.stderr` (`Lines` + `::bytes`; unread `p.stderr` passes through unless `unconsumedStderr: #suppress`); `p.status : #ok | #exit(code: int[1..=255]) | #signal(Signal) | #outOfMemory(#limit | #system) | #timeout`. Unread failing statuses bubble out of their enclosing block like push acknowledgments.
- **Child stopping protocol:** When a deadline expires or all views are released, the runtime sends `SIGTERM` followed by `SIGCONT` to the child's process group, waits the running-time grace period (`CLOCK_MONOTONIC`, default `10 s`, configurable via `with kill(#term, grace: d, warnAfter: w)` where `grace > 0` is statically required, or immediate `with kill(#kill)`), then terminates every descendant with `SIGKILL` (via Linux cgroup v2 `cgroup.kill`, keeping the first process unreaped until `osRelease` to prevent PGID reuse). A warning lists any remaining uninterruptible processes after `warnAfter` (`2 s` default).
- **No orphaned descendants:** A dedicated helper process monitors the Zed process via `pidfd` and kills the entire `children` cgroup v2 subtree (or registered `pidfd` groups) if the Zed process exits or receives `SIGKILL`.
- **OOM attribution:** On Linux cgroup v2, `memory.events` distinguishes child limit OOM (`oom > 0` → `#outOfMemory(#limit)`), host/parent OOM (`oom == 0, oom_kill > 0` → `#outOfMemory(#system)`), and external `kill -9` (`#signal(#sigkill)`).
- **Portable OS intrinsics:** All stdlib process/I/O logic builds over twelve OS intrinsics (`osSpawn`, `osFindProgram`, `osStopPolitely`, `osStopNow`, `osWait`, `osAllGone`, `osRemaining`, `osRelease`, `osRead`/`osWrite`/`osClose`, `osMonotonicTime` on `CLOCK_BOOTTIME`, `osRunningTimer` on `CLOCK_MONOTONIC`, `osEntropy`). On Windows, `osSpawn` enforces `PATH`-only search, exact `CommandLineToArgvW` quoting, 32,767-char limit checks, and safe `cmd.exe` quoting for batch files after stripping trailing dots/spaces.

### Compile-Time `S0` OS/ISA Tree-Shaking (`target_os()`, `target_isa()`, and `TargetSpec`)

**Normative.** Zed has **zero** preprocessor directives (`#ifdef`) or conditional-compilation attributes (`#[cfg(...)]`). Cross-platform OS and ISA dispatch is written as ordinary Zed `if` / `match` guards over stratum-`S0` target queries (`target_os()`, `target_isa()`) or an immutable, host-independent `TargetSpec` record (`libzed.sys.arch`: `OsKind = #linux | #macos | #windows | #wasi`, `IsaKind = #x86_64 | #aarch64 | #wasm32`, `AbiKind`, `BinFormat`, `SimdTier`, `single_core`, `no_threads`, `freestanding`, `cryptosafe_hw`, `page_size_bytes`):

1. **Unconditional whole-program type checking:** Every OS and ISA adapter (`linux`, `macos`, `windows`, `wasi`; `x86_64`, `aarch64`, `wasm32`) is imported and type-checked on every build, eliminating latent cross-platform bit-rot in unselected targets.
2. **Exact `0 B` erasure of unselected targets:** Once `target_os()`, `target_isa()`, or `TargetSpec` is fixed at compile time (`S0`), partial evaluation folds every target `if` / `match` guard to its single selected arm, and interprocedural ZIR tree-shaking prunes every unselected OS/ISA branch, helper function, constant string literal (such as foreign OS syscalls, DLL names, or `libSystem` symbols), and runtime adapter to **zero bytes (`0 B`)** in the emitted binary.
3. **Runtime substrate collapse:** Selecting `single_core`, `no_threads`, `freestanding`, or `wasm32-wasi` similarly collapses OS thread pools onto `SerialScheduler` and erases atomic reference counting to plain increments at `S0`, while keeping compilation hermetic (`BuildEnv` carries no host paths, host clocks, or host CPU features).

---

## 6.6 Ordered Output, Port Commutation, Seeded PRNG, and Pure Regions

### Valid Push Targets

A push `t <- v` or `t[k] <- v` is valid iff `t` names: (1) an output port or write view (at most one `::` view on the target; stack views bind first as `out = p::bytes.via(c); out <- v;`), (2) a declared accumulator (`hist: int ->? int with reducer((+));`), or (3) a loop generation variable `x'` or receiver field inside a method.

### Keypath Output Ordering

Every push into a `Stream` output port receives a total **write keypath**: the sequence of enclosing frame coordinates (wave stamp, loop step, collection key, generation, or FFI callback invocation count) interleaved with each frame's static post-order site rank, extended by `m`'s key order on `p <- m`. Progress tracking releases entries once no smaller keypath can arrive (relaxed by `order(#wave)` or `order(#arrival)`).

### Five `commutes` Values and `concurrency(k)`

Two operations — including unforced backward demand cones of unordered operands of any operator, call, or constructor (such as `x = readPort(); y = readPort(); z = x + y;`) — that have no dependency edge (`@after`, value flow, loop steps, or ordered `for` keys) and reach `writesExternal` or `readsOrderDependentExternal` are **rejected at compile time** (`E_CONCURRENT_EXTERNAL_EFFECT`, §6.1) unless the port's `commutes` facet permits reordering:

| `p::commutes` | Meaning | Examples |
|---|---|---|
| `#all` | Any two operations yield identical results and state in either order | `main::args`, `m.env`, `@stateless` FFI, commutative reducer port |
| `#interchangeable` | Any two operations have equivalent meaning in any order, each bound to its own keypath; **never CSE'd or merged** (clocks `now()`/`wallTime()` still require `@after` across concurrent operand pairs because relative timestamps are order-dependent) | `randomBytes(n)`, `seededRandom`, port constructors, `spawn`/`run`, declared FFI |
| `#keypath` | Writes ordered deterministically by write keypath over ordered levels | `m.stdout`, `m.stderr`, `log`, `Stream` outputs |
| `#distinctKeys` | All reads commute; writes commute when keys are proved distinct (normalized paths for `Files`) | `main::files`, stored collections |
| `#none` | No two operations commute (default for user ports and stateful FFI) | Stateful sockets, unannotated FFI |

`with concurrency(k)` is orthogonal to `commutes`: it bounds simultaneous in-flight operations without changing program acceptance (rejecting only re-entrant self-deadlock where a `concurrency(1)` callback re-enters the same port).

### Seeded Random Numbers (`seededRandom`), Immutable Value-Threaded `Random`, and CSPRNG Entropy Monitoring

- **Keypath-keyed `seededRandom(seed: s)`:** Produces a deterministic counter-based generator (`r.bytes(n)`, `r.below(n)` with rejection sampling) keyed solely by `s` and the draw's **keypath**: length-prefixed LEB128 keypath hashed via chained full 72-round Threefish-256 into a per-draw key `k`, followed by counter blocks `Threefish256_k(0, 1, ...)`. Draws run concurrently in `map`/`for` with bit-identical results across any parallelism and may be speculated/replayed.
- **Immutable value-threaded deterministic `Random` (`Random.from_seed`, `libzed.random.prng`):** For sequential and explicitly fork-join algorithms, `Random.from_seed(seed)` (and 4-word `random_from_seed4`, with zero-state fallback) provides an immutable value-threaded `Random` object tagged `mode: #seededPrng` combining **SplitMix64** seed expansion with Blackman & Vigna **Xoshiro256++** (`PortCaps = []`, zero `port(Random)` grant required). Every draw returns `(value, next_rng)` — `next_u64`, unbiased Lemire/multi-word rejection `next_int_range` (`| #invalidRange`), exact 53-bit `next_f64`, `next_bool`, `next_bytes`, and Fisher-Yates `shuffle` — so Perceus `RC == 1` updates state in-place with zero mutable places and zero heap allocations per draw. Deterministic parallel stream splitting **`split()`** advances `left` by the official `2^128`-step jump polynomial while deriving `right` through nonlinear SplitMix64 avalanche, preventing binary-tree jump commutativity collisions.
- **Cryptographic CSPRNG (`Random.system` / `CryptoRandom`) & Continuous NIST SP 800-90B Entropy Health Monitoring (`libzed.random.{csprng, entropy_monitor}`):** Secret keys, nonces, and tokens **MUST** use OS-seeded cryptographic entropy (`randomBytes(n)` or `Random.system()`, requiring `port(Random)` — backed via `S0` OS dispatch by Linux `getrandom`, macOS `getentropy`, Windows `BCryptGenRandom(BCRYPT_USE_SYSTEM_PREFERRED_RNG)`, and WASI `random_get`). `Random.system()` constructs an immutable value-threaded **RFC 8439 ChaCha20 DRBG** (`CryptoRandom`, tagged `mode: #cryptoCsprng`) with fast-key-erasure ratcheting after every non-empty output call for backtracking resistance, paired with a continuous **NIST SP 800-90B `EntropyMonitor`** enforcing three fail-closed invariants over every seed, reseed, and draw:
  1. **Repetition Count Test (RCT, §4.4.1):** Tracks consecutive identical raw byte samples and immediately fails closed with **`#entropyHealthFailed`** when `run_len >= rct_cutoff` (default `6`).
  2. **Adaptive Proportion Test (APT, §4.4.2):** Counts occurrences of each window's anchor byte (`apt_window = 64` / cutoff `13` default, or canonical NIST 512-sample byte window / cutoff `41`) and fails closed with **`#entropyHealthFailed`** when `apt_count >= apt_cutoff`.
  3. **Entropy-bit floor & reseed budget (`EntropyHealth = #healthy | #degraded | #failed`):** Requires `>= 256` bits of healthy entropy (`min_entropy_bits`) on seed and reseed and enforces a bounded output limit (`reseed_limit`, default `64 KiB`, reporting `#degraded` at `>= 75%` consumed), failing closed with **`#insufficientEntropy`** when unseeded, under-seeded, or budget-exhausted, and permanently latching `#failed` once a health test trips.
  4. **Fail-closed misuse separation (`#nonCryptoRng`):** Passing a seeded non-cryptographic `Random` (`mode: #seededPrng`) to any cryptographic API (`crypto_next_bytes`, `crypto_next_u64`, `reseed`, `crypto_health`, `crypto_bytes_remaining`) fails closed with **`#nonCryptoRng`**, ensuring deterministic PRNGs can never silently substitute for CSPRNG material.

### Port Operations Inside `map`, `where`, and `for`

- **`map` and `where`:** Accept only **order-independent** port operations (`#all`, `#interchangeable` outside keypathless `fold`/definedness `fix`, `#distinctKeys` with key proved injective in the family key, `#keypath` over an ordered level).
- **`for`:** Splits bindings cleanly into parallel `fam` (pure and order-independent bindings) and serial `gen` over ordered ranks (any binding reaching a non-order-independent port op), reindexed bijectively back to keys.

---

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
  [Section 3.8](./03-collections-and-remapping.md#38-layered-codecs-via-and-then)
- Streams, hierarchical wave stamps, and DBSP incremental execution:
  [Chapter 5: Streams, Waves & DBSP](./05-streams-waves-and-dbsp.md)
- FFI memory ownership, releases, and security taint tracking:
  [Part V: FFI & Interoperability](../05-compilation-and-runtime/06-ffi-and-interoperability.md)
