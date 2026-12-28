# Networking and Persistence

Quick-start wiki reference for Zed's `PortCaps = [#net]` live multi-OS sockets, pure-Zed RFC-1035 DNS resolution, `libzed::net` protocol stack, linear `mustConsume` / `onAbort` transactions, `libzed::zedqlite` pure-Zed SQLite 3 port, and `taint` / `@sanitizer` boundary security. For complete API tables and invariants, see [`NET_PERSISTENCE_AND_ZEDQLITE.md`](../v091_features/NET_PERSISTENCE_AND_ZEDQLITE.md).

- **Related Wiki Pages:** [Language Features](./Language-Features-v091.md) | [Concurrency and Blocking](./Concurrency-and-Blocking.md)
- **Ecosystem:** <https://zedpl.org/> | [`ZedPL/zedc`](https://github.com/ZedPL/zedc) | [`ZedPL/libzed`](https://github.com/ZedPL/libzed)

## 1. Multi-OS Live Sockets & Pure-Zed DNS (`PortCaps = [#net]`)

Live networking requires `PortCaps = [#net]` (manifest grant `port(Socket)`; omitting it fails closed to `#permissionDenied` at compile time) and runs on the Zero-C-Shim pure-Zed OS socket layer (Linux `__rt_syscall6`, macOS `libSystem.B.dylib`, Windows `ws2_32.dll`, WASI Preview 1 & 2) with pure `PortCaps = []` protocol codecs:

- **25 capability-gated surface socket builtins (`lower_builtins_table.zed` / `s1_gap_net*.zed`):**
  - TCP: `netTcpListen`, `netTcpConnect`, `netTcpAccept`, `netTcpSend`, `netTcpRecv`, `netTcpSendBytes`, `netTcpRecvBytes`, `netTcpShutdown`
  - UDP: `netUdpBind`, `netUdpSendTo`, `netUdpRecvFrom`, `netUdpSendToBytes`, `netUdpRecvFromBytes`
  - Unix domain: `netUnixListen`, `netUnixConnect`, `netUnixAccept`
  - Introspection, options, poll, close: `netLocalAddr`, `netPeerAddr`, `netSetReadTimeout`, `netSetWriteTimeout`, `netSetNodelay`, `netSetKeepalive`, `netSetNonblocking`, `netPoll`, `netClose`
- **`libzed::net` facades & pure codecs:** `libzed::net::socket` (`tcp_listener_bind`, `tcp_stream_connect`, `udp_socket_bind`), `libzed::net::socket_unix` (`UnixListener`, `PollFd`), `http1`, `http2_hpack`, `websocket`, and `@cryptosafe` `libzed::crypto::tls13_record_fsm`.
- **Pure-Zed RFC-1035 DNS (zero `libc` `getaddrinfo`):** `rt_os.os_net_dns` (`dns_resolve_host`, `dns_resolve_host_all`, `dns_resolve_reverse`, `dns_resolve_with_config`, `dns_parse_host_port`) and pure-RT exports (`s1_net_resolve_host`, `s1_net_resolve_host_all`, `s1_net_resolve_reverse`, `s1_net_resolve_reverse_word`, `s1_net_parse_host_port`) with IPv4/IPv6 literals, `/etc/hosts`, `localhost`, `/etc/resolv.conf` (`search` + `ndots`), UDP + `TC=1` TCP fallback, 8-hop `CNAME` chasing, reverse `PTR`, `#pointerLoop` protection, and `ZED_DNS_*` test overrides.

<pre><code>PortCaps = [<b>#net</b>];

ping_loopback() -&gt; <b>Utf8String</b> {
    lfd = netTcpListen("127.0.0.1:0") <b>else</b> _ -&gt; <b><i>@sentinel</i></b> -1;
    addr = netLocalAddr(lfd) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> "";
    cfd = netTcpConnect(addr) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> -1;
    _ev = netPoll(lfd, 1, 1000) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> 0;
    sfd = netTcpAccept(lfd) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> -1;
    _n = netTcpSend(cfd, "ping") <b>else</b> _ -&gt; <b><i>@sentinel</i></b> 0;
    got = netTcpRecv(sfd, 64) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> "";
    _c = netClose(sfd) is <b>#ok</b> &amp;&amp; netClose(cfd) is <b>#ok</b> &amp;&amp; netClose(lfd) is <b>#ok</b>;
    got
}</code></pre>

## 2. Linear Transactions, `libzed::zedqlite`, & Taint / `@sanitizer`

```mermaid
stateDiagram-v2
    [*] --> Active: "zedqlite_begin_txn / zedqlite_store_begin_txn"
    Active --> Active: "exec / query / savepoint / set"
    Active --> Committed: "commit(tx)"
    Active --> RolledBack: "rollback(tx)"
    Active --> Aborted: "onAbort(tx) (abnormal unwind)"
    Committed --> [*]
    RolledBack --> [*]
    Aborted --> [*]
```

- **Enforced outcomes:** `ZedqliteTxn` and `ZedqliteStoreTxn` carry `with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref) with onAbort(onAbort::ref)` (plus optional `hint: "..."`) — forgetting to `commit` or `rollback` is a compile-time error, and abnormal unwinding triggers automatic `onAbort` rollback.
- **SQL facade & DB-backed `Map` store:** `zedqlite_open_memory`, `zedqlite_open_bytes`, `zedqlite_export_bytes`, `zedqlite_prepare`, `zedqlite_bind_value`, `zedqlite_step`, `zedqlite_exec`, and `ZedqliteMapStore` (`zedqlite("table_name")`) provide an authentic SQLite 3 B-tree pager and VDBE engine with binary `.sqlite` compatibility with `libsqlite3`.
- **Taint & `@sanitizer`:** Tag untrusted socket/user inputs `with taint(#user)`; code sinks (SQL query strings, HTML markup, process paths) require `with taint(#clean)` and may only be lowered through auditable `@sanitizer` functions (bound SQL parameters via `zedqlite_bind_value` accept arbitrary taint directly).

## 3. Verification, Math, & Benchmarking Quick Reference

| Surface | Shipped Mechanism |
| --- | --- |
| **Contracts & Proofs** | `@ensure(p)`, `@invariant(p)`, `law`, `@measure(e)`, `@cost`, `@equivalent`, `@refines`, 9-rung ladder, `1,085` locked Lean 4 modules (`lean --trust=0`) |
| **Holes & Theories** | `?` typed holes (`E_TYPED_HOLE` / `E_HOLE_REMAINING`), interface-pinned `zed.proof` reuse |
| **Collections & Provenance** | BiMaps `{ k <-> v }`, `::keypath`/`::origin`, `as`/`into` `#reindex` remaps |
| **Numerics** | `libzed::tensor::linalg` (`lu_factor`, `lu_solve`, `cholesky_factor`, `qr`, `eigen`, AD, DLPack v1) & `gk15_panel` / `gk15_integrate` (`G7, K15` Gauss-Kronrod quadrature) |
| **Introspection & Bench** | `::zir`, `::shape`, hygienic `compile(...)`, `stage1 bench --runs 5 --json <file.zed>` |
