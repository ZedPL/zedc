# Networking and Persistence (`v0.9.1`)

Quick-start wiki reference for Zed `v0.9.1`'s `PortCaps = [#net]` multi-OS sockets, `libzed::net` protocol stack, linear `mustConsume` / `onAbort` transactions, `libzed::zedqlite` pure-Zed SQLite 3 port, and verification/math tooling. For complete API tables and invariants, see [`NET_PERSISTENCE_AND_ZEDQLITE.md`](../v091_features/NET_PERSISTENCE_AND_ZEDQLITE.md).

- **Related Wiki Pages:** [Language Features (`v0.9.1`)](./Language-Features-v091.md) | [Concurrency and Blocking](./Concurrency-and-Blocking.md)
- **Ecosystem:** <https://zedpl.org/> | [`ZedPL/zedc`](https://github.com/ZedPL/zedc) | [`ZedPL/libzed`](https://github.com/ZedPL/libzed)

## 1. Multi-OS Sockets & Protocols (`PortCaps = [#net]`)

Live networking requires `PortCaps = [#net]` and runs on the Zero-C-Shim pure-Zed OS socket layer (Linux, macOS, Windows, WASI) with pure `PortCaps = []` protocol codecs:

- **TCP / UDP / Unix sockets:** `libzed::net::socket` (`tcp_listener_bind`, `tcp_stream_connect`, `tcp_stream_send_all`, `tcp_stream_recv`, `udp_socket_bind`) and `libzed::net::socket_unix` (`UnixListener`, `PollFd`).
- **Live RFC-1035 DNS:** `libzed::net::dns_live` (zero libc `getaddrinfo`; `/etc/hosts`, `/etc/resolv.conf`, UDP + `TC=1` TCP fallback, reverse `PTR`).
- **Pure codecs:** `libzed::net::http1` (RFC 9110/9112), `libzed::net::http2_hpack` (RFC 7541), `libzed::net::websocket` (RFC 6455), and `@cryptosafe` `libzed::crypto::tls13_record_fsm` (RFC 8446).

## 2. Linear Transactions & `libzed::zedqlite`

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

- **Enforced outcomes:** `ZedqliteTxn` and `ZedqliteStoreTxn` carry `with mustConsume(by: [commit, rollback], else: "rollback") with onAbort(onAbort)` — forgetting to `commit` or `rollback` is a compile-time error, and abnormal unwinding triggers automatic `onAbort` rollback.
- **DB-backed `Map` store:** `ZedqliteMapStore` (`zedqlite("table_name")`) backs `get`, `set`, `remove`, `contains`, `len`, and `keys` with an authentic `zedqlite` SQLite 3 B-tree table and unique index, with `.sqlite` binary import/export interoperable with `libsqlite3`.

## 3. Verification, Math, & Benchmarking Quick Reference

| Surface | Shipped `v0.9.1` Mechanism |
| --- | --- |
| **Contracts & Proofs** | `@ensure(p)`, `@invariant(p)`, `law`, `@measure(e)`, `@cost`, `@equivalent`, `@refines`, 9-rung ladder, `1,085` locked Lean 4 modules (`lean --trust=0`) |
| **Holes & Theories** | `?` typed holes (`E_TYPED_HOLE` / `E_HOLE_REMAINING`), interface-pinned `zed.proof` reuse |
| **Collections & Provenance** | BiMaps `{ k <-> v }`, `::keypath`/`::origin`, `as`/`into` `#reindex` remaps |
| **Numerics** | `libzed::tensor::linalg` (`lu_factor`, `lu_solve`, `cholesky_factor`, `qr`, `eigen`, AD, DLPack v1) & `gk15_panel` (`G7, K15` Gauss-Kronrod quadrature) |
| **Introspection & Bench** | `::zir`, `::shape`, hygienic `compile(...)`, `stage1 bench --runs 5 --json <file.zed>` |
