# Zed Networking, Pure-Zed DNS, Enforced-Outcome Persistence, `zedqlite`, and Taint Security

This document specifies Zed's live multi-OS TCP/UDP/Unix socket stack (`PortCaps = [#net]`), pure-Zed RFC-1035 DNS resolver (zero `libc` `getaddrinfo`), linear enforced-outcome transactions (`mustConsume` / `onAbort`), DB-backed `with store(...)` collections, the pure-Zed `libzed::zedqlite` SQLite 3 port, taint / `@sanitizer` boundary security, and the verification, numerical, introspection, and benchmarking surfaces across [`ZedPL/zedc`](https://github.com/ZedPL/zedc) and [`ZedPL/libzed`](https://github.com/ZedPL/libzed).

- **Website & Docs:** <https://zedpl.org/>
- **Wiki Quick-Start:** [Networking and Persistence](../wiki/Networking-and-Persistence.md)
- **Related Guides:** [Language & Syntax](./LANGUAGE_AND_SYNTAX_V091.md) | [Concurrency, Blocking, and Reactive Systems](./CONCURRENCY_BLOCKING_AND_REACTIVE.md)
- **Normative Specs:** [`design/03-core-calculus-and-semantics/06-ports-capabilities-and-units.md`](../../design/03-core-calculus-and-semantics/06-ports-capabilities-and-units.md) | [`design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md`](../../design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md) | [`design/04-type-system-and-verification/06-contracts-and-proofs.md`](../../design/04-type-system-and-verification/06-contracts-and-proofs.md)

## 1. Live Multi-OS Sockets (`PortCaps = [#net]`) & `libzed::net` Protocol Stack

All live network I/O is capability-gated under **`PortCaps = [#net]`** (manifest grant `port(Socket)`, canonicalized from short alias `net`; `lower_chunks_net.zed::mod_port_caps_allows_net` also accepts `#socket`, `"net"`, `"socket"`, `"port(Socket)"`, `"all"`, or `net: true`). Calling any socket builtin without the network capability fails closed at compile time to `#permissionDenied` with zero external runtime calls emitted.

Every live socket call runs on the Zero-C-Shim pure-Zed OS socket layer (`zed/prelude/rt_os/os_net_{linux,macos,windows,wasi}.zed` and `zed/prelude/rt_exports_s1_gap/s1_gap_net{,_dgram,_aux,_addr}.zed`, linked into `libzed_rt_pure.a` with zero `libc` or C shims). Pure wire codecs and protocol state machines live in `PortCaps = []` modules so they are deterministically testable without live sockets.

```mermaid
flowchart TD
    APP["Application Module (PortCaps = [#net])"] --> BUILTIN["25 Surface Socket Builtins (netTcp*, netUdp*, netUnix*, netPoll, netClose)"]
    APP --> SOCK["libzed::net::socket / socket_unix (TCP, UDP, AF_UNIX, PollFd)"]
    APP --> DNS["Pure-Zed RFC-1035 DNS (os_net_dns / s1_net_resolve_*)"]
    BUILTIN --> RT["Pure-Zed Multi-OS Socket Bridge (Linux, macOS, Windows, WASI)"]
    SOCK --> PROTO["Pure Protocol Codecs (PortCaps = []): HTTP/1.1, HTTP/2 HPACK, WebSocket, TLS 1.3"]
    SOCK --> RT
    DNS --> RT
```

### 1.1 All 25 Capability-Gated Surface Socket Builtins & Pure-RT Exports

Verified against `zed/selfhost/stage1_driver/lower_builtins_table.zed`, `zed/selfhost/resolve/grants_caps_base.zed`, `zed/prelude/rt_exports_s1_gap/s1_gap_net.zed`, and `s1_gap_net_dgram.zed`:

| Category | Surface Builtin | Pure-RT `@export_c` Symbol | Return Type / Key Semantics |
| --- | --- | --- | --- |
| **TCP Listener & Connect** | `netTcpListen(addr)` | `s1_net_tcp_listen` | `int \| #permissionDenied \| #ioError \| #timeout` (`SO_REUSEADDR`, `SOCK_CLOEXEC`, backlog `128`, IPv4/IPv6) |
| **TCP Listener & Connect** | `netTcpConnect(addr)` | `s1_net_tcp_connect` | `int \| #permissionDenied \| #ioError \| #timeout` (`host:port` or `[ipv6]:port`) |
| **TCP Listener & Connect** | `netTcpAccept(fd)` | `s1_net_tcp_accept` | `int \| #notFound \| #permissionDenied \| #ioError \| #timeout` (`accept4(..., SOCK_CLOEXEC)`) |
| **TCP Stream I/O** | `netTcpSend(fd, text)` | `s1_net_tcp_send` | `int \| #notFound \| #permissionDenied \| #ioError \| #timeout` (`MSG_NOSIGNAL` write loop) |
| **TCP Stream I/O** | `netTcpRecv(fd, max_bytes)` | `s1_net_tcp_recv` | `Utf8String \| #notFound \| #permissionDenied \| #limitExceeded \| #invalidUtf8 \| #ioError \| #timeout` (`""` on EOF) |
| **TCP Stream I/O** | `netTcpSendBytes(fd, data)` | `s1_net_tcp_send_bytes` | `int \| #notFound \| #permissionDenied \| #ioError \| #timeout` (lossless `Bytes`) |
| **TCP Stream I/O** | `netTcpRecvBytes(fd, max_bytes)` | `s1_net_tcp_recv_bytes` | `Bytes \| #notFound \| #permissionDenied \| #limitExceeded \| #ioError \| #timeout` |
| **TCP Stream I/O** | `netTcpShutdown(fd, how)` | `s1_net_tcp_shutdown` | `#ok \| #notFound \| #permissionDenied \| #ioError \| #timeout` (`how`: `0` rd, `1` wr, `2` rdwr) |
| **UDP Datagrams** | `netUdpBind(addr)` | `s1_net_udp_bind` | `int \| #permissionDenied \| #ioError \| #timeout` (`SO_REUSEADDR`, `SOCK_CLOEXEC`) |
| **UDP Datagrams** | `netUdpSendTo(fd, addr, text)` | `s1_net_udp_send_to` | `int \| #notFound \| #permissionDenied \| #ioError \| #timeout` |
| **UDP Datagrams** | `netUdpRecvFrom(fd, max_bytes)` | `s1_net_udp_recv_from` | `(Utf8String, Utf8String) \| #notFound \| #permissionDenied \| #limitExceeded \| #invalidUtf8 \| #ioError \| #timeout` (`(peer, body)`) |
| **UDP Datagrams** | `netUdpSendToBytes(fd, addr, data)` | `s1_net_udp_send_to_bytes` | `int \| #notFound \| #permissionDenied \| #ioError \| #timeout` |
| **UDP Datagrams** | `netUdpRecvFromBytes(fd, max_bytes)` | `s1_net_udp_recv_from_bytes` | `(Utf8String, Bytes) \| #notFound \| #permissionDenied \| #limitExceeded \| #ioError \| #timeout` |
| **Unix Domain Sockets** | `netUnixListen(path)` / `netUnixConnect(path)` / `netUnixAccept(fd)` | `s1_net_unix_listen` / `s1_net_unix_connect` / `s1_net_unix_accept` | `AF_UNIX` stream listener, client connect, and `accept4` |
| **Addresses & Options** | `netLocalAddr(fd)` / `netPeerAddr(fd)` | `s1_net_local_addr` / `s1_net_peer_addr` | `Utf8String \| #notFound \| #permissionDenied \| #ioError \| #timeout` (`getsockname` / `getpeername`) |
| **Addresses & Options** | `netSetReadTimeout(fd, ms)` / `netSetWriteTimeout(fd, ms)` | `s1_net_set_read_timeout` / `s1_net_set_write_timeout` | `#ok \| ...` (`SO_RCVTIMEO` / `SO_SNDTIMEO`, `0` disables timeout) |
| **Addresses & Options** | `netSetNodelay(fd, on)` / `netSetKeepalive(fd, on)` / `netSetNonblocking(fd, on)` | `s1_net_set_nodelay` / `s1_net_set_keepalive` / `s1_net_set_nonblocking` | `#ok \| ...` (`TCP_NODELAY`, `SO_KEEPALIVE`, `O_NONBLOCK`) |
| **Readiness & Close** | `netPoll(fd, events, timeout_ms)` / `netClose(fd)` | `s1_net_poll` / `s1_net_close` | `netPoll` returns revents mask (`POLLIN=1`, `POLLOUT=4`, `POLLERR=8`, `POLLHUP=16`, `POLLNVAL=32`); `netClose` closes descriptor |

### 1.2 Multi-OS Pure-Zed Socket Adapters & `libzed::net` Protocols

| Layer | Source Module | `PortCaps` | Platform / Protocol Details |
| --- | --- | --- | --- |
| **Linux x86-64 / ARM64 / RV64** | `zed/prelude/rt_os/os_net_linux.zed` | `[]` | Direct `__rt_syscall6` (`socket`/`bind`/`listen`/`accept4`/`connect`/`sendto`/`recvfrom`/`poll` or `ppoll`/`setsockopt`/`fcntl`/`close`), automatic `EINTR` retry, zero `libc` |
| **macOS ARM64 / x86-64** | `zed/prelude/rt_os/os_net_macos.zed` | `[]` | `/usr/lib/libSystem.B.dylib` Darwin BSD ABI (`sin_len=16`, `sin6_len=28`, `AF_INET6=30`, `SO_NOSIGPIPE=0x1022`) |
| **Windows x86-64 / ARM64** | `zed/prelude/rt_os/os_net_windows.zed` | `[]` | Winsock2 `ws2_32.dll` (`WsaLifecycle` refcounted `WSAStartup`/`WSACleanup`, `AF_INET6=23`, 16 B `WSAPOLLFD`/`WSAPoll` flag translation, `WSAGetLastError`) |
| **WASI Preview 1 & 2** | `zed/prelude/rt_os/os_net_wasi.zed` | `[]` | `wasi_snapshot_preview1` (`sock_accept`, `sock_recv`, `sock_send`, `sock_shutdown`, `fd_close`, `poll_oneoff`) + `wasi:sockets/{tcp,udp,instance-network}@0.2.0` + `wasi:io/poll@0.2.0` |
| **`libzed` Socket Facades** | `ZedPL/libzed/src/net/{socket,socket_unix}.zed` | `[#net]` | `tcp_listener_bind`, `tcp_listener_accept`, `tcp_stream_connect`, `tcp_stream_send_all`, `tcp_stream_recv`, `tcp_stream_send_bytes`, `tcp_stream_recv_bytes`, `tcp_stream_set_nodelay`, `tcp_stream_set_keepalive`, `tcp_stream_set_nonblocking`, `tcp_stream_poll`, `tcp_stream_shutdown`, `tcp_stream_close`, `udp_socket_bind`, `UnixListener`, `PollFd` |
| **Pure Protocol Codecs** | `ZedPL/libzed/src/net/{http1,http2_hpack,websocket}.zed`, `src/crypto/tls13_record_fsm.zed` | `[]` | RFC 9110/9112 HTTP/1.1, RFC 7541 HTTP/2 HPACK (61 static entries, 64 KiB dynamic cap, Huffman EOS check), RFC 6455 WebSocket, `@cryptosafe` RFC 8446 TLS 1.3 record FSM & key schedule |

### 1.3 Runnable Live TCP & UDP Loopback Example

Verified under native strict `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` and Valgrind Memcheck (`0` errors, `0` leaks):

<pre><code>PortCaps = [<b>#net</b>];

<i>/// Live TCP loopback round-trip exercising text + binary Bytes + half-close shutdown.</i>
tcp_loopback_demo() -&gt; <b>bool</b> {
    lfd = netTcpListen("127.0.0.1:0") <b>else</b> _ -&gt; <b><i>@sentinel</i></b> -1;
    <b>if</b> lfd &lt; 0 {
        <b>false</b>
    } <b>else</b> {
        addr = netLocalAddr(lfd) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> "";
        cfd = netTcpConnect(addr) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> -1;
        ev = netPoll(lfd, 1, 2000) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> 0;
        sfd = netTcpAccept(lfd) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> -1;
        _nd = netSetNodelay(cfd, <b>true</b>) is <b>#ok</b>;
        _rt = netSetReadTimeout(sfd, 1000) is <b>#ok</b>;
        sent = netTcpSend(cfd, "hello_zed_tcp") <b>else</b> _ -&gt; <b><i>@sentinel</i></b> -1;
        got = netTcpRecv(sfd, 64) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> "";
        _sh = netTcpShutdown(cfd, 1) is <b>#ok</b>;
        eof = netTcpRecv(sfd, 64) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> "ERR";
        _c1 = netClose(sfd) is <b>#ok</b>;
        _c2 = netClose(cfd) is <b>#ok</b>;
        _c3 = netClose(lfd) is <b>#ok</b>;
        bitAnd(ev, 1) != 0 &amp;&amp; sent == 13 &amp;&amp; got == "hello_zed_tcp" &amp;&amp; eof == ""
    }
}

<i>/// Live UDP loopback datagram exchange returning peer address and payload.</i>
udp_loopback_demo() -&gt; <b>bool</b> {
    u1 = netUdpBind("127.0.0.1:0") <b>else</b> _ -&gt; <b><i>@sentinel</i></b> -1;
    u2 = netUdpBind("127.0.0.1:0") <b>else</b> _ -&gt; <b><i>@sentinel</i></b> -1;
    a1 = netLocalAddr(u1) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> "";
    a2 = netLocalAddr(u2) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> "";
    n = netUdpSendTo(u1, a2, "hello_zed_udp") <b>else</b> _ -&gt; <b><i>@sentinel</i></b> -1;
    (peer, msg) = netUdpRecvFrom(u2, 128) <b>else</b> _ -&gt; <b><i>@sentinel</i></b> (("", ""));
    _c1 = netClose(u1) is <b>#ok</b>;
    _c2 = netClose(u2) is <b>#ok</b>;
    n == 13 &amp;&amp; peer == a1 &amp;&amp; msg == "hello_zed_udp"
}</code></pre>

---

## 2. Pure-Zed RFC-1035 DNS Resolution (Zero `libc` `getaddrinfo`) & Cross-OS `fs_stat`/`fs_list_dir_with_meta`

Zed resolves hostnames and reverse `PTR` records through a 100% pure-Zed RFC-1035 DNS resolver with **zero `libc` `getaddrinfo`/`getnameinfo`/`gethostbyname` calls** (162 UDP + 6 TCP mock-DNS cases, Valgrind `0` errors / `0` leaks), alongside zero-C-shim cross-OS file metadata (`fs_stat`, `fs_lstat`, `fs_list_dir_with_meta` in `zed/selfhost/stage1_driver/lower_fs_meta.zed`, `zed/prelude/rt_exports_s1_gap/s1_gap_fs_meta.zed`, and `s1_gap_fs_meta_os.zed` decoding native `struct stat`/`getdents64`, Darwin 64-bit, Windows `WIN32_FILE_ATTRIBUTE_DATA`/`WIN32_FIND_DATAW`, and WASI `__wasi_filestat_t`/`__wasi_dirent_t` with `0` leaks):

| Layer | Module | Verified Exported APIs |
| --- | --- | --- |
| **Pure-Zed OS Resolver** | `zed/prelude/rt_os/os_net_dns.zed` | `dns_resolve_host(host)`, `dns_resolve_host_all(host)`, `dns_resolve_reverse(ip)`, `dns_resolve_with_config(host, hosts_txt, resolv_txt, def_port, tmo_ov)`, `dns_resolve_reverse_with_config(...)`, `dns_parse_hosts`, `dns_hosts_lookup`, `dns_hosts_reverse`, `dns_parse_resolv_conf`, `dns_expand_search`, `dns_query_server`, `dns_udp_exchange`, `dns_tcp_exchange`, `dns_addrinfo_encode`, `dns_addrinfo_decode`, `dns_gai_symbol` |
| **Pure-Zed DNS Wire Codec** | `zed/prelude/rt_os/os_net_dns_wire.zed` | `dns_encode_query`, `dns_decode_header`, `dns_decode_packet`, `dns_canonical_ip`, `dns_format_ipv4`, `dns_format_ipv6`, `dns_parse_host_port`, `dns_reverse_name`, `DnsResolveErr`, `DnsWireErr` (`#pointerLoop`, `#badPointer`, `#truncated`, `#labelTooLong`, `#nameTooLong`) |
| **Pure-RT C-ABI Exports** | `zed/prelude/rt_exports_s1_gap/s1_gap_net_dns.zed` | `s1_net_resolve_host`, `s1_net_resolve_host_all`, `s1_net_resolve_reverse`, `s1_net_resolve_reverse_word`, `s1_net_parse_host_port` (all 5 exported in `libzed_rt_pure_full.a`) |

**Deterministic resolution pipeline:**
1. **IPv4 / RFC 5952 IPv6 literal fast-path:** Canonicalizes literal IPs immediately without network traffic.
2. **`/etc/hosts` lookup:** Parses IPv4/IPv6 aliases (override path via `ZED_DNS_HOSTS_FILE` for hermetic testing).
3. **`localhost` fast-path:** Resolves `localhost` / `localhost.localdomain` deterministically to `["127.0.0.1", "::1"]`.
4. **`/etc/resolv.conf` + RFC-1035 wire queries:** Parses `nameserver`, `search`, `domain`, and `options ndots/timeout/attempts` (overridable via `ZED_DNS_RESOLV_CONF`, `ZED_DNS_PORT`, `ZED_DNS_TIMEOUT_MS`), issues UDP `A` (`1`) and `AAAA` (`28`) queries with bounded 8-hop `CNAME` chasing, automatically falls back to 2-byte length-prefixed TCP when the truncation bit `TC=1` is set, supports reverse `in-addr.arpa`/`ip6.arpa` `PTR` (`12`) queries, and fails closed with `#pointerLoop` / `#malformedPacket` on cyclic compression pointers.

<pre><code>PortCaps = [];

<b>import</b> rt_os.os_net_dns.{dns_resolve_with_config, dns_resolve_reverse_with_config};
<b>import</b> rt_os.os_net_dns_wire.{dns_parse_host_port};

<i>/// Hermetic pure-Zed DNS lookup against in-memory hosts and resolv.conf configuration.</i>
resolve_demo() -&gt; <b>bool</b> {
    hosts = "127.0.0.1 api.local\n::1 api6.local\n";
    fwd_ok = <b>match</b> dns_resolve_with_config("api.local", hosts, "", 53, 500) {
        <b>#ok</b>(ips) -&gt; ips.len == 1 &amp;&amp; (ips[0] <b>else</b> <b>#outOfBounds</b> -&gt; <b><i>@sentinel</i></b> "") == "127.0.0.1",
        <b>#err</b>(_) -&gt; <b>false</b>,
    };
    rev_ok = <b>match</b> dns_resolve_reverse_with_config("::1", hosts, "", 53, 500) {
        <b>#ok</b>(name) -&gt; name == "api6.local",
        <b>#err</b>(_) -&gt; <b>false</b>,
    };
    hp_ok = <b>match</b> dns_parse_host_port("[::1]:8443") {
        <b>#ok</b>(hp) -&gt; hp.host == "::1" &amp;&amp; hp.port == 8443 &amp;&amp; hp.is_ipv6,
        <b>#err</b>(_) -&gt; <b>false</b>,
    };
    fwd_ok &amp;&amp; rev_ok &amp;&amp; hp_ok
}</code></pre>

---

## 3. Enforced Outcomes (`mustConsume` / `onAbort`), DB-Backed `with store(...)`, `libzed::zedqlite`, & Taint / `@sanitizer`

### 3.1 Linear Enforced Outcomes (`mustConsume` & `onAbort`)

Zed enforces resource and transaction finalization workspace-wide at compile time via linear facets (`zed/selfhost/stage1_driver/static_must_consume*.zed`, `lower_must_consume.zed`, `zed/selfhost/check/ports_consume.zed`, `libzed-framework/src/zedqlite/zedqlite_txn.zed`):

- **`with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)`** (with optional `hint: "..."`): Every normal control-flow path holding the linear handle must explicitly pass it to one of the listed typed consumer symbol references (`commit::ref` or `rollback::ref`, carrying their exact static function types via `sym::ref` without eager evaluation). Dropping or double-consuming the handle fails closed with `E_UNCONSUMED_RESOURCE`.
- **`with onAbort(onAbort::ref)`:** On abnormal Step-2 stop-release unwinding, the runtime automatically invokes the quoted abort handler `onAbort::ref` (which delegates to `rollback(tx)`), guaranteeing ACID cleanup with zero leaked handles.

### 3.2 DB-Backed Collections (`with store(...)` & `s1_gap_store`)

Attaching `with store(...)` elaborates a collection into a capability port backed by the pure-RT `s1_gap_store` engine (`zed/prelude/rt_exports_s1_gap/s1_gap_store.zed`, `s1_gap_store_aux.zed`, `zed/selfhost/check/persist_store_wire.zed`, `design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md` §6.8):

- **Compile-time pinned schema:** Reads require `StoreRow <: ProgramRow` (width subtyping for column projection); writes require `ProgramRow <: StoreRequiredCols` (covering every `NOT NULL` column without a default).
- **Demand-driven index pushdown & pure-RT hooks:** Fusion and erasure stop at the store boundary so `Map` operations lower directly to `s1_store_open`, `s1_store_map_get`, `s1_store_map_set`, `s1_store_map_remove`, `s1_store_map_contains`, `s1_store_map_len`, `s1_store_begin`, `s1_store_commit`, `s1_store_commit_if_dirty`, `s1_store_rollback`, `s1_store_gen`, `s1_store_close`, and `s1_store_map_{keys,vals}` (supporting memory, atomic durable KV/file, and pluggable `zedqlite` SQLite hooks; Valgrind `0` leaks), preserving `#notFound` for missing rows vs `#none` for SQL `NULL`.
- **Startup catalog handshake:** Verifies a fingerprint of used columns against the live catalog before the first query (`ZST1` column symbol-table encoding).

### 3.3 `zedqlite` Pure-Zed SQLite 3 Port (`ZedPL/libzed-framework`)

[`ZedPL/libzed-framework`](https://github.com/ZedPL/libzed-framework) ships **`zedqlite`** (`src/zedqlite/{zedqlite,zedqlite_txn,zedqlite_store}.zed`, `PortCaps = []`), a pure value-threaded SQLite 3 engine with an authentic B-tree pager, SQL parser, VDBE bytecode compiler/executor, and binary `.sqlite` format interoperability with `libsqlite3`:

- **Core SQL facade (`src/zedqlite/zedqlite.zed`):** `zedqlite_open_memory()`, `zedqlite_open_bytes(raw)`, `zedqlite_export_bytes(db)`, `zedqlite_prepare`, `zedqlite_bind_value`, `zedqlite_step` (`#stepRow | #stepDone | #stepErr`), `zedqlite_exec`, `zedqlite_finalize`, `zedqlite_close`.
- **Linear ACID transactions (`src/zedqlite/zedqlite_txn.zed`):** `ZedqliteTxn` (`ZedqliteTxnState with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref) with onAbort(onAbort::ref)`), `zedqlite_begin_txn`, `zedqlite_txn_exec`, `zedqlite_txn_query`, nested savepoints (`zedqlite_txn_savepoint`, `zedqlite_txn_release`, `zedqlite_txn_rollback_to`), `commit`, `rollback`, `onAbort`.
- **DB-backed `Map` store (`src/zedqlite/zedqlite_store.zed`):** `zedqlite(table)` constructs a `ZedqliteStoreSpec` for `ZedqliteMapStore`, backing `get`, `set`, `remove`, `contains`, `len`, and `keys` directly with a `zedqlite` table and unique B-tree index, plus linear `ZedqliteStoreTxn` (`zedqlite_store_begin_txn`, `zedqlite_store_txn_set`, `zedqlite_store_txn_get`, `zedqlite_store_commit`, `zedqlite_store_rollback`, `zedqlite_store_on_abort`).

<pre><code>PortCaps = [];

<b>import</b> src.zedqlite.zedqlite.{zedqlite_open_memory};
<b>import</b> src.zedqlite.zedqlite_store.{
    ZedqliteMapStore,
    ZedqliteStoreTxn,
    zedqlite,
    zedqlite_store_begin_txn,
    zedqlite_store_commit,
    zedqlite_store_get,
    zedqlite_store_open_db,
    zedqlite_store_rollback,
    zedqlite_store_txn_set,
};

<i>/// Atomically updates a DB-backed Map store using linear mustConsume transaction enforcement.</i>
update_user_role(user_id: <b>Utf8String</b>, role: <b>Utf8String</b>) -&gt; <b>Utf8String</b> | <b>#notFound</b> | <b>#err</b>(<b>Utf8String</b>) {
    db = zedqlite_open_memory();
    store = zedqlite_store_open_db(db, zedqlite("user_roles")) <b>else</b> <b>#err</b>(e) -&gt; <b>return</b> <b>#err</b>(e);
    tx = zedqlite_store_begin_txn(store) <b>else</b> <b>#err</b>(e) -&gt; <b>return</b> <b>#err</b>(e);
    tx1 = zedqlite_store_txn_set(tx, user_id, role);
    <b>if</b> role.byte_len == 0 {
        rolled = zedqlite_store_rollback(tx1);
        zedqlite_store_get(rolled, user_id)
    } <b>else</b> {
        committed = zedqlite_store_commit(tx1) <b>else</b> <b>#err</b>(e) -&gt; <b>return</b> <b>#err</b>(e);
        zedqlite_store_get(committed, user_id)
    }
}</code></pre>

### 3.4 SQLi Taint Noninterference (`taint(#clean)`) & `@sanitizer` at Network / SQL Sinks

Zed enforces compile-time taint noninterference across string concatenation (`++`), string interpolation (`"${x}"`), closures, records, and higher-order calls (`zed/selfhost/stage1_driver/static_taint_pure_ext.zed`, `zed/selfhost/check/taint/`, `zed/corpus/20-taint.zed`, verified end-to-end by `w229_10_rtg_zedqlite_taint_txn_mapstore.zed`, `design/04-type-system-and-verification/04-facets-units-and-security-part2.md` §6.1):

- **Untrusted ingress & SQLi sink discipline:** `m.args`, `m.env`, `m.stdin`, and network inputs carry untrusted taint (`with taint(#user)` / `with taint(#untrusted)`; secrets use `with taint(#secret)`). SQL query sinks (`zedqlite_exec(q: Utf8String with taint(#clean))`), HTML templates, compiled regexes, and child-process paths require `Utf8String with taint(#clean)` — passing raw `m.args`, `m.env`, `m.stdin`, or concatenated untrusted text fails closed at compile time with `E_TAINT_PARAM_VIOLATION` / `E_TAINT_RETURN_VIOLATION`, whereas bound SQL parameters (`zedqlite_bind_value`) accept arbitrary taint safely without interpolation.
- **Auditable `@sanitizer` trust points:** Only a function explicitly annotated **`@sanitizer`** may lower taint from `#user` / `#untrusted` to `#clean`. Every `@sanitizer` is indexed and counted in the compiler's security obligations report; inside `@cryptosafe`, timing analysis continues treating secret inputs as `#secret` even if a sanitizer lowers the return taint for callers.

<pre><code><i>/// Escapes HTML metacharacters, lowering `taint(#user)` to `taint(#clean)` as an auditable trust point.</i>
<b><i>@sanitizer</i></b>
escape_html(s: <b>Utf8String</b> <b>with</b> <b>taint</b>(<b>#user</b>)) -&gt; <b>Utf8String</b> <b>with</b> <b>taint</b>(<b>#clean</b>) = s
    .split("&amp;")
    .concat("&amp;amp;")
    .split("&lt;")
    .concat("&amp;lt;")
    .split("&gt;")
    .concat("&amp;gt;");

<i>/// Interpolation preserves taint; passing raw `msg` without `escape_html` is rejected statically.</i>
render_banner(msg: <b>Utf8String</b> <b>with</b> <b>taint</b>(<b>#user</b>)) -&gt; <b>Utf8String</b> <b>with</b> <b>taint</b>(<b>#clean</b>) =
    "&lt;p&gt;${escape_html(msg)}&lt;/p&gt;";</code></pre>

---

## 4. Verification, Numerical, Introspection, and Benchmarking Surfaces

### 4.1 Contracts, 9-Rung Discharge Ladder, & Lean 4 Proof Verification

- **Contracts & obligations (`design/04-type-system-and-verification/06-contracts-and-proofs.md`):** Zed unifies postconditions (`@ensure(p)`), loop/state invariants (`@invariant(p)`), parameter/return refinement types, `law` declarations, termination `@measure(e)`, `@cost` complexity assertions, `@equivalent(inputs:)` switches, and relational `@refines(spec_fn, by: eps)` error bounds into a single content-addressed obligation record discharged through a 9-rung ladder (from exhaustive evaluation & domain reasoning through Hoare loop induction, bounded model checking, checked 10-constructor `Proof` certificates / LCF tactics, and explicit `@assume` waivers).
- **Lean 4 zero-trust verification:** `verify/lean/ZedVerify.lean` and `verify/lean/baseline.lock` lock `1,085` top-level Lean 4 modules (`1,268` `.lean` files, `2,241` axiom-guarded core theorems — including Perceus in-place reuse, `OutcomeDisjointRestitution`, `BiMapInvolutionSubtype`, `FPTaylor` error bounds, and `BilinearCert` replay) verified under `lean --trust=0 -DwarningAsError=true` with zero `sorryAx` and a strict axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`).
- **Typed holes & interface-pinned theories:** Value and proof holes (`?`) emit `E_TYPED_HOLE` with expected type and scope context (`zed/tooling/agent_review/typed_holes.zed` gates production builds with `E_HOLE_REMAINING`). `zed.proof` pins obligations to **interface/theory signatures** (never provider implementations), so swapping verified providers reuses caller proofs without re-checking.

### 4.2 BiMaps, `KeyPath` Provenance, and `#remap` (`as`/`into`)

- **Bijective Maps (`K <-> V`):** Literal `{ k <-> v }` and spread `{ ...a, ...b }` preserve bijectivity left-to-right, evicting conflicting prior keys or values (`design/03-core-calculus-and-semantics/03-collections-and-remapping-part2.md`).
- **`KeyPath` provenance (`zed/selfhost/check/elab/lower_expr_keypath.zed`):** Runtime provenance queries (`::keypath`, `::origin`, `origin.show`, `origin.keypath`, `::keypaths`, `::names`) lower to `KeypathQuery` with zero overhead when unused.
- **Remapping (`as`/`into` -> `#reindex`, `zed/selfhost/check/elab/lower_expr_remap.zed`):** Declarative collection re-indexing and `><` reductions elaborate to validated, RC-balanced `#reindex` operations preserving the Remap Conservation Law.

### 4.3 `Tensor` / `linalg` and Adaptive Gauss-Kronrod Quadrature

- **`libzed::tensor` (`src/tensor/`):** Dense `Tensor` operations (`core.zed`, `ops.zed`, `contract.zed`), linear algebra (`linalg.zed`: `norm_l1`, `norm_inf`, `norm_l2`, `norm_frobenius`, `solve_lower_triangular`, `solve_upper_triangular`, `lu_factor`, `lu_solve`, `lu_det`, `lu_inv`, `cholesky_factor`, `cholesky_solve`), QR (`qr.zed`), eigensolvers (`eigen.zed`), reverse/forward AD (`ad.zed`, `decomp_ad.zed`), low-bit quantization (`quant.zed`, `low_bit_quant.zed`), and DLPack v1 interop (`dlpack_v1.zed`).
- **Adaptive 15-point Gauss-Kronrod (`G7, K15`) quadrature (`zed/selfhost/stage1_driver/lower_integral_gk.zed`):** `gk15_panel(f: f64 -> f64, a: f64, b: f64) -> (f64, f64)` and `gk15_integrate(f, a, b, tol, max_depth) -> f64` integrate arbitrary `f64 -> f64` functions on `[a, b]` (exact for polynomials up to degree 23 per panel) with adaptive subdivision bounded by `tol` and `max_depth`.

### 4.4 Compile-Time Introspection, Hygienic `compile(...)`, & `stage1 bench`

- **Introspection & hygienic code generation (`design/04-type-system-and-verification/06-contracts-and-proofs.md` §8):** Zed replaces separate `@comptime`/`@specialize` and text `@macro`/`quote` systems with `::zir`, `::shape`, `::fields`, `::constraints`/`::min`/`::max`/`::range`, `::cost`, and `::grade` introspective reads plus hygienic `compile(...)` over hash-consed `Zir` DAGs (where local binders are positionally addressed so generated code is hygienic by construction) and automatic `S0` universal partial evaluation (`mix`).
- **Built-in `stage1 bench` (`zed/selfhost/stage1_driver/run_src_cmd_bench.zed`):** Runs workspace-aware benchmarks with real monotonic-clock aggregation (`BenchStats`: `runs`, `size`, `min_ns`, `max_ns`, `total_ns`, `mean_ns`, `last_value`):

```bash
stage1 bench --runs 5 --size 1000 --deny-warnings --dot-assign --json path/to/bench.zed
```
