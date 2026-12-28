# Networking and Persistence

Quick-start wiki reference for Zed's `PortCaps = [#net]` live multi-OS sockets, pure-Zed RFC-1035 DNS resolution, cross-OS `fs_stat`/`fs_lstat`/`fs_list_dir_with_meta`, `libzed::net` protocol stack, linear `mustConsume` / `onAbort` transactions (`sym::ref`), DB-backed `with store(...)` Map index lookups (`s1_gap_store`), `libzed_framework::zedqlite` pure-Zed SQLite 3 port, and SQLi `taint(#clean)` / `@sanitizer` boundary security. For complete API tables and invariants, see [`NET_PERSISTENCE_AND_ZEDQLITE.md`](../v091_features/NET_PERSISTENCE_AND_ZEDQLITE.md).

- **Related Wiki Pages:** [Language Features](./Language-Features-v091.md) | [Concurrency and Blocking](./Concurrency-and-Blocking.md)
- **Ecosystem:** <https://zedpl.org/> | [`ZedPL/zedc`](https://github.com/ZedPL/zedc) | [`ZedPL/libzed`](https://github.com/ZedPL/libzed) | [`ZedPL/libzed-framework`](https://github.com/ZedPL/libzed-framework)

## 1. Multi-OS Live Sockets, Pure-Zed DNS, & Cross-OS File Metadata

Live networking requires `PortCaps = [#net]` (manifest grant `port(Socket)`; omitting it fails closed to `#permissionDenied` at compile time) and runs on the Zero-C-Shim pure-Zed OS socket layer (Linux `__rt_syscall6`, macOS `libSystem.B.dylib`, Windows `ws2_32.dll`, WASI Preview 1 & 2) with pure `PortCaps = []` protocol codecs:

- **25 capability-gated surface socket builtins (`lower_builtins_table.zed` / `s1_gap_net*.zed`):**
  - TCP: `netTcpListen`, `netTcpConnect`, `netTcpAccept`, `netTcpSend`, `netTcpRecv`, `netTcpSendBytes`, `netTcpRecvBytes`, `netTcpShutdown`
  - UDP: `netUdpBind`, `netUdpSendTo`, `netUdpRecvFrom`, `netUdpSendToBytes`, `netUdpRecvFromBytes`
  - Unix domain: `netUnixListen`, `netUnixConnect`, `netUnixAccept`
  - Introspection, options, poll, close: `netLocalAddr`, `netPeerAddr`, `netSetReadTimeout`, `netSetWriteTimeout`, `netSetNodelay`, `netSetKeepalive`, `netSetNonblocking`, `netPoll`, `netClose`
- **`libzed::net` facades & pure codecs:** `libzed::net::socket` (`tcp_listener_bind`, `tcp_stream_connect`, `udp_socket_bind`), `libzed::net::socket_unix` (`UnixListener`, `PollFd`), `http1`, `http2_hpack`, `websocket`, and `@cryptosafe` `libzed::crypto::tls13_record_fsm`.
- **Pure-Zed RFC-1035 DNS (zero `libc` `getaddrinfo`):** `rt_os.os_net_dns` (`dns_resolve_host`, `dns_resolve_host_all`, `dns_resolve_reverse`, `dns_resolve_with_config`, `dns_parse_host_port`) and pure-RT exports (`s1_net_resolve_host`, `s1_net_resolve_host_all`, `s1_net_resolve_reverse`, `s1_net_resolve_reverse_word`, `s1_net_parse_host_port`) with IPv4/IPv6 literals, `/etc/hosts`, `localhost`, `/etc/resolv.conf` (`search` + `ndots`), UDP + `TC=1` TCP fallback, 8-hop `CNAME` chasing, reverse `PTR`, `#pointerLoop` protection, and `ZED_DNS_*` test overrides.
- **Cross-OS Zero-C-Shim File Metadata (`fs_stat`, `fs_lstat`, `fs_list_dir_with_meta`):** Lowered by `zed/selfhost/stage1_driver/lower_fs_meta.zed` to pure-RT binary decoders (`s1_gap_fs_meta.zed`, `s1_gap_fs_meta_os.zed`) across Linux x86-64/ARM64/RV64 (`SYS_newfstatat`/`SYS_getdents64`), macOS Darwin 64-bit, Windows (`WIN32_FILE_ATTRIBUTE_DATA`/`WIN32_FIND_DATAW`), and WASI Preview 1 (`__wasi_filestat_t`/`__wasi_dirent_t`), returning normalized `FileMeta` / `[DirEntryMeta]` or `#notFound | #permissionDenied | #ioError`.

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

## 2. Linear `mustConsume`/`onAbort`, `with store(...)`, `zedqlite`, & SQLi `taint(#clean)` / `@sanitizer`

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

- **Enforced outcomes (`mustConsume` / `onAbort` + `sym::ref`):** `ZedqliteTxn` and `ZedqliteStoreTxn` carry `with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref) with onAbort(onAbort::ref)` (plus optional `hint: "..."`) — enforced workspace-wide by `static_must_consume*.zed` and lowered by `lower_must_consume.zed` (`E_UNCONSUMED_RESOURCE` if dropped, plus runtime double-consume guards and automatic `onAbort` rollback on abnormal unwind).
- **DB-backed `with store(...)` Map index lookups (`s1_gap_store.zed`):** `with store(...)` lowers Map lookups/mutations directly to pure-RT `s1_store_open`, `s1_store_map_get`, `s1_store_map_set`, `s1_store_map_remove`, `s1_store_map_contains`, `s1_store_map_len`, `s1_store_begin`, `s1_store_commit`, `s1_store_commit_if_dirty`, `s1_store_rollback`, `s1_store_gen`, `s1_store_close`, and `s1_store_map_{keys,vals}` over Perceus-RC handles (memory, durable atomic KV/file, and pluggable `zedqlite` hooks, Valgrind `0` leaks).
- **Pure-Zed `zedqlite` SQLite 3 Port (`ZedPL/libzed-framework/src/zedqlite/`):** `zedqlite_open_memory`, `zedqlite_open_bytes`, `zedqlite_export_bytes`, `zedqlite_prepare`, `zedqlite_bind_value`, `zedqlite_step`, `zedqlite_exec`, and `ZedqliteMapStore` (`zedqlite("table_name")`) provide an authentic SQLite 3 B-tree pager and VDBE engine with binary `.sqlite` compatibility with `libsqlite3`.
- **SQLi `taint(#clean)` & `@sanitizer`:** Static taint checking (`static_taint_pure_ext.zed`, verified by `w229_10_rtg_zedqlite_taint_txn_mapstore.zed`) rejects passing raw `m.args`, `m.env`, `m.stdin`, or concatenated `#untrusted`/`#user` strings into `zedqlite_exec(q: Utf8String with taint(#clean))` with `E_TAINT_PARAM_VIOLATION` / `E_TAINT_RETURN_VIOLATION`; untrusted text may only enter SQL query strings through an auditable `@sanitizer` function, while bound parameters (`zedqlite_bind_value`) accept arbitrary taint safely.

## 3. Verification, Math, & Benchmarking Quick Reference

| Surface | Shipped Mechanism |
| --- | --- |
| **Contracts & Proofs** | `@ensure(p)`, `@invariant(p)`, `law`, `@measure(e)`, `@cost`, `@equivalent`, `@refines`, 9-rung ladder, `1,085` locked Lean 4 modules (`lean --trust=0`) |
| **Holes & Theories** | `?` typed holes (`E_TYPED_HOLE` / `E_HOLE_REMAINING`), interface-pinned `zed.proof` reuse |
| **Collections & Provenance** | BiMaps `{ k <-> v }`, `::keypath`/`::origin`, `as`/`into` `#reindex` remaps |
| **Numerics** | Platform `libzed::linalg` (`lu_factor`, `lu_solve`, `cholesky_factor`, `qr`, `eigen`) + Framework `libzed_framework::tensor` (AD, quant, DLPack v1) & `gk15_panel` / `gk15_integrate` (`G7, K15` Gauss-Kronrod quadrature) |
| **Introspection & Bench** | `::zir`, `::shape`, hygienic `compile(...)`, `stage1 bench --runs 5 --json <file.zed>`, `zedqlite_bench_runner.zed` |
