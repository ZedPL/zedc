# Zed `v0.9.1` Networking, Enforced-Outcome Persistence, `zedqlite`, and Verification Surface

This document specifies Zed `v0.9.1`'s live multi-OS socket and protocol stack (`PortCaps = [#net]`), linear enforced-outcome transactions (`mustConsume` / `onAbort`), DB-backed `with store(...)` collections, the pure-Zed `libzed::zedqlite` SQLite 3 port, and the verification, mathematical, introspection, and benchmarking surfaces across [`ZedPL/zedc`](https://github.com/ZedPL/zedc) and [`ZedPL/libzed`](https://github.com/ZedPL/libzed).

- **Website & Docs:** <https://zedpl.org/>
- **Wiki Quick-Start:** [Networking and Persistence](../wiki/Networking-and-Persistence.md)
- **Related `v0.9.1` Guides:** [Language & Syntax (`v0.9.1`)](./LANGUAGE_AND_SYNTAX_V091.md) | [Concurrency, Blocking, and Reactive Systems](./CONCURRENCY_BLOCKING_AND_REACTIVE.md)
- **Normative Specs:** [`design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md`](../../design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md) | [`design/04-type-system-and-verification/06-contracts-and-proofs.md`](../../design/04-type-system-and-verification/06-contracts-and-proofs.md)

## 1. Live Multi-OS Sockets & `libzed::net` Protocol Stack

All live network I/O is capability-gated under **`PortCaps = [#net]`** and backed by the Zero-C-Shim pure-Zed OS socket layer (`zed/prelude/rt_os/{os_net_linux,os_net_macos,os_net_windows,os_net_wasi,os_net_dns,os_net_dns_sys,os_net_dns_wire}.zed`, linked into `libzed_rt_pure.a` with zero libc `getaddrinfo` or C shims). Pure wire codecs and state machines live in `PortCaps = []` modules so they are deterministically testable without sockets.

```mermaid
flowchart TD
    APP["Application Module (PortCaps = [#net])"] --> SOCK["libzed::net::socket / socket_unix (TCP, UDP, AF_UNIX, PollFd)"]
    APP --> DNS["libzed::net::dns_live (RFC-1035 UDP + TC=1 TCP, /etc/hosts, PTR)"]
    SOCK --> PROTO["Pure Protocol Codecs (PortCaps = []): HTTP/1.1, HTTP/2 HPACK, WebSocket, TLS 1.3"]
    SOCK --> RT["Pure-Zed Multi-OS Socket Bridge (Linux, macOS, Windows, WASI)"]
    DNS --> RT
```

| Layer | Module (`ZedPL/libzed`) | `PortCaps` | Key APIs & Standards |
| --- | --- | --- | --- |
| **TCP / UDP Sockets** | `src/net/socket.zed` | `[#net]` | `tcp_listener_bind`, `tcp_listener_accept`, `tcp_stream_connect`, `tcp_stream_send_all`, `tcp_stream_recv`, `tcp_stream_send_bytes`, `tcp_stream_recv_bytes`, `tcp_stream_set_nodelay`, `tcp_stream_set_keepalive`, `tcp_stream_set_nonblocking`, `tcp_stream_poll`, `tcp_stream_shutdown`, `tcp_stream_close`, `udp_socket_bind` |
| **Unix Domain Sockets** | `src/net/socket_unix.zed` | `[#net]` | `AF_UNIX` `UnixListener`, `PollFd` readiness polling, timeouts, half-close shutdown |
| **RFC-1035 Live DNS** | `src/net/dns_live.zed`, `src/net/dns.zed` | `[#net]` / `[]` | `s1_net_resolve_host_all`, `s1_net_resolve_reverse`, `s1_net_parse_host_port`; IPv4/IPv6 literal fast-paths, `/etc/hosts`, `/etc/resolv.conf` (`search` + `ndots`), CNAME chasing, UDP + `TC=1` TCP fallback, reverse `PTR`, compression-pointer loop rejection (`#pointerLoop`) |
| **HTTP/1.1** | `src/net/http1.zed` | `[]` | RFC 9110 / RFC 9112 request/response parser & encoder, chunked transfer encoding, case-insensitive headers, persistent connection framing (`http1_parse_response`, `http1_parse_response_eof`) |
| **HTTP/2 HPACK** | `src/net/http2_hpack.zed` | `[]` | RFC 7541 static (61 entries) & dynamic header table (32 B overhead, FIFO eviction, 64 KiB hard cap), canonical Huffman codec with strict EOS padding validation |
| **WebSocket** | `src/net/websocket.zed` | `[]` | RFC 6455 frame codec (`WS_OP`, `WS_CLOSE`), masking/unmasking, close payload codec, SHA-1 `Sec-WebSocket-Accept` handshake |
| **TLS 1.3** | `src/crypto/tls13_record_fsm.zed`, `tls13_key_schedule.zed` | `[]` | `@cryptosafe` RFC 8446 transcript-hash state machine, encrypted record framing/unframing (max plaintext `16_384 B`), §4.1.3 downgrade sentinel guard, strict Appendix A.1 FSM (`TlsHsState`) |

---

## 2. Enforced Outcomes (`mustConsume` / `onAbort`), DB-Backed `with store(...)`, and `libzed::zedqlite`

### 2.1 Linear Enforced Outcomes (`mustConsume` & `onAbort`)

Zed enforces resource and transaction finalization at compile time via linear facets (`zed/selfhost/check/persist_store_wire.zed`, `libzed/src/zedqlite/zedqlite_txn.zed`):

- **`with mustConsume(by: [commit, rollback], else: "rollback")`:** Every normal control-flow path holding the linear handle must explicitly pass it to one of the listed terminal consumers (`commit` or `rollback`). Dropping or ignoring the handle is a static compile error.
- **`with onAbort(onAbort)`:** On abnormal Step-2 stop-release unwinding, the runtime automatically invokes `onAbort` (which delegates to `rollback(tx)`), guaranteeing ACID cleanup with zero leaked handles.

### 2.2 DB-Backed Collections (`with store(...)`)

Attaching `with store(...)` elaborates a collection into a capability port (`design/03-core-calculus-and-semantics/06-ports-capabilities-and-units-part2.md` §6.8, `zed/selfhost/check/persist_store_wire.zed`):

- **Compile-time pinned schema:** Reads require `StoreRow <: ProgramRow` (width subtyping for column projection); writes require `ProgramRow <: StoreRequiredCols` (covering every `NOT NULL` column without a default).
- **Demand-driven index pushdown:** Fusion and erasure stop at the store boundary so `Map` lookups push directly to the store's B-tree / unique index, preserving `#notFound` for missing rows vs `#none` for SQL `NULL`.
- **Startup catalog handshake:** Verifies a fingerprint of used columns against the live catalog before the first query (`ZST1` column symbol-table encoding).

### 2.3 `libzed::zedqlite` Pure-Zed SQLite 3 Port

[`ZedPL/libzed`](https://github.com/ZedPL/libzed) ships **`libzed::zedqlite`** (`src/zedqlite/{zedqlite,zedqlite_txn,zedqlite_store}.zed`, `PortCaps = []`), a pure value-threaded SQLite 3 engine with an authentic B-tree pager, SQL parser, VDBE bytecode compiler/executor, and binary `.sqlite` format interoperability with `libsqlite3`:

- **Core database API (`src/zedqlite/zedqlite.zed`):** `zedqlite_open_memory()`, `zedqlite_open_bytes(raw)`, `zedqlite_export_bytes(db)`, `zedqlite_prepare`, `zedqlite_bind_value`, `zedqlite_step` (`#stepRow | #stepDone | #stepErr`), `zedqlite_exec`, `zedqlite_finalize`, `zedqlite_close`.
- **Linear ACID transactions (`src/zedqlite/zedqlite_txn.zed`):** `ZedqliteTxn` (`ZedqliteTxnState with mustConsume(by: [commit, rollback], else: "rollback") with onAbort(onAbort)`), `zedqlite_begin_txn`, `zedqlite_txn_exec`, `zedqlite_txn_query`, nested savepoints (`zedqlite_txn_savepoint`, `zedqlite_txn_release`, `zedqlite_txn_rollback_to`), `commit`, `rollback`, `onAbort`.
- **DB-backed `Map` store (`src/zedqlite/zedqlite_store.zed`):** `zedqlite(table)` constructs a `ZedqliteStoreSpec` for `ZedqliteMapStore`, backing `get`, `set`, `remove`, `contains`, `len`, and `keys` directly with a `zedqlite` table and unique B-tree index, plus linear `ZedqliteStoreTxn` (`zedqlite_store_begin_txn`, `zedqlite_store_txn_set`, `zedqlite_store_txn_get`, `zedqlite_store_commit`, `zedqlite_store_rollback`, `zedqlite_store_on_abort`).

```zed
PortCaps = [];

import src.zedqlite.zedqlite.{zedqlite_open_memory};
import src.zedqlite.zedqlite_store.{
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

/// Atomically updates a DB-backed Map store using linear mustConsume transaction enforcement.
update_user_role(user_id: Utf8String, role: Utf8String) -> Utf8String | #notFound | #err(Utf8String) {
    db = zedqlite_open_memory();
    store = zedqlite_store_open_db(db, zedqlite("user_roles")) else #err(e) -> return #err(e);
    tx = zedqlite_store_begin_txn(store) else #err(e) -> return #err(e);
    tx1 = zedqlite_store_txn_set(tx, user_id, role);
    if role.byte_len == 0 {
        rolled = zedqlite_store_rollback(tx1);
        zedqlite_store_get(rolled, user_id)
    } else {
        committed = zedqlite_store_commit(tx1) else #err(e) -> return #err(e);
        zedqlite_store_get(committed, user_id)
    }
}
```

---

## 3. Verification, Numerical, Introspection, and Benchmarking Surfaces

### 3.1 Contracts, 9-Rung Discharge Ladder, & Lean 4 Proof Verification

- **Contracts & obligations (`design/04-type-system-and-verification/06-contracts-and-proofs.md`):** Zed unifies postconditions (`@ensure(p)`), loop/state invariants (`@invariant(p)`), parameter/return refinement types (which express preconditions directly on types rather than a separate `@requires` attribute), `law` declarations, termination `@measure(e)`, `@cost` complexity assertions, `@equivalent(inputs:)` switches, and relational `@refines(spec_fn, by: eps)` error bounds into a single content-addressed obligation record discharged through a 9-rung ladder (from exhaustive evaluation & domain reasoning through Hoare loop induction, bounded model checking, checked 10-constructor `Proof` certificates / LCF tactics, and explicit `@assume` waivers).
- **Lean 4 zero-trust verification:** `verify/lean/ZedVerify.lean` and `verify/lean/baseline.lock` lock `1,085` top-level Lean 4 modules (`1,268` `.lean` files, `2,241` axiom-guarded core theorems — including Perceus in-place reuse, `OutcomeDisjointRestitution`, `BiMapInvolutionSubtype`, `FPTaylor` error bounds, and `BilinearCert` replay) verified under `lean --trust=0 -DwarningAsError=true` with zero `sorryAx` and a strict axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`). *(In-place reuse is verified automatically via Perceus `RC == 1` analysis, `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, and Lean 4 proofs rather than a separate `@fip` surface attribute.)*
- **Typed holes & interface-pinned theories:** Value and proof holes (`?`) emit `E_TYPED_HOLE` with expected type and scope context (`zed/tooling/agent_review/typed_holes.zed` gates production builds with `E_HOLE_REMAINING`). `zed.proof` pins obligations to **interface/theory signatures** (never provider implementations), so swapping verified providers reuses caller proofs without re-checking.

### 3.2 BiMaps, `KeyPath` Provenance, and `#remap` (`as`/`into`)

- **Bijective Maps (`K <-> V`):** Literal `{ k <-> v }` and spread `{ ...a, ...b }` preserve bijectivity left-to-right, evicting conflicting prior keys or values (`design/03-core-calculus-and-semantics/03-collections-and-remapping-part2.md`).
- **`KeyPath` provenance (`zed/selfhost/check/elab/lower_expr_keypath.zed`):** Runtime provenance queries (`::keypath`, `::origin`, `origin.show`, `origin.keypath`, `::keypaths`, `::names`) lower to `KeypathQuery` with zero overhead when unused.
- **Remapping (`as`/`into` -> `#reindex`, `zed/selfhost/check/elab/lower_expr_remap.zed`):** Declarative collection re-indexing and `><` reductions elaborate to validated, RC-balanced `#reindex` operations preserving the Remap Conservation Law.

### 3.3 `Tensor` / `linalg` and Adaptive Gauss-Kronrod Quadrature

- **`libzed::tensor` (`src/tensor/`):** Dense `Tensor` operations (`core.zed`, `ops.zed`, `contract.zed`), linear algebra (`linalg.zed`: `norm_l1`, `norm_inf`, `norm_l2`, `norm_frobenius`, `solve_lower_triangular`, `solve_upper_triangular`, `lu_factor`, `lu_solve`, `lu_det`, `lu_inv`, `cholesky_factor`, `cholesky_solve`), QR (`qr.zed`), eigensolvers (`eigen.zed`), reverse/forward AD (`ad.zed`, `decomp_ad.zed`), low-bit quantization (`quant.zed`, `low_bit_quant.zed`), and DLPack v1 interop (`dlpack_v1.zed`).
- **Adaptive 15-point Gauss-Kronrod (`G7, K15`) quadrature (`zed/selfhost/stage1_driver/lower_integral_gk.zed`):** `gk15_panel(f: f64 -> f64, a: f64, b: f64) -> (f64, f64)` integrates arbitrary `f64 -> f64` functions on `[a, b]` (exact for polynomials up to degree 23 per panel) with adaptive subdivision bounded by `tol` and `max_depth`.

### 3.4 Compile-Time Introspection, Hygienic `compile(...)`, & `stage1 bench`

- **Introspection & hygienic code generation (`design/04-type-system-and-verification/06-contracts-and-proofs.md` §8):** Rather than separate `@comptime`/`@specialize` macro syntax, Zed provides `::zir`, `::shape`, `::fields`, `::constraints`/`::min`/`::max`/`::range`, `::cost`, and `::grade` introspective reads plus hygienic `compile(...)` over hash-consed `Zir` DAGs (where local binders are positionally addressed so generated code is hygienic by construction) and automatic `S0` universal partial evaluation.
- **Built-in `stage1 bench` (`zed/selfhost/stage1_driver/run_src_cmd_bench.zed`):** Runs workspace-aware benchmarks with real monotonic-clock aggregation (`BenchStats`: `runs`, `size`, `min_ns`, `max_ns`, `total_ns`, `mean_ns`, `last_value`):

```bash
stage1 bench --runs 5 --size 1000 --deny-warnings --dot-assign --json path/to/bench.zed
```
