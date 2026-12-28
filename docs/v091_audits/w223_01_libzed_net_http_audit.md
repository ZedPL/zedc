# libzed Network, HTTP Server & Taint Security Audit (`w223_01`)

**Scope**: `libzed` directories `src/net/` (25 files), `src/net_server/` (8 files), and `src/http_arena_server/` (12 files) — **45 `.zed` files total**.  
**Audited Commits**: `libzed` `406dda9`, `zedc` `4f19194`, compiler binary `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`).  
**Audit Dimensions**: (1) `s1_v25 check` cleanliness, (2) taint sinks & sources (URLs, headers, hosts, socket addresses, Unix paths, DNS), (3) missing `with taint(#clean)` / `@sanitizer` boundaries, (4) `PortCaps` & `zed.manifest` capability grants, and (5) concrete security, protocol, DoS, and RC/FD-lifecycle bugs.

---

## 1. Executive Summary

| Dimension | Result | Key Takeaway |
|---|---|---|
| `s1_v25 check` (all 45 files) | **45/45 PASS, 0 FAIL** | **28 warnings** (`W_UNCALLED_TEST_FN` in 9 test files); **0 warnings** across all 30 production/driver/benchmark files. |
| Taint annotations (`with taint(...)`, `@sanitizer`, `#clean`, `#untrusted`) | **0 / 45 files** | **Systemic gap**: 0 taint sink guards, 0 taint source tags on `@foreign` network reads, and 0 `@sanitizer` boundaries across the entire networking stack. |
| Capability grants (`PortCaps` vs `zed.manifest`) | **4/4 live modules matched; 2 gaps** | `src.net.{dns_live,socket,socket_rt,socket_unix}` declare `PortCaps = [#net]` and match `zed.manifest`. Gaps: (a) `src/net/tests/net_live_rtg_tests.zed:10` uses `PortCaps = [#net]` + `@foreign("c", "gn_sys6")` without a manifest grant; (b) `dns_live.zed:5-6` reads `/etc/hosts` and `/etc/resolv.conf` inside `@foreign` under `#net` only; (c) 24 pure modules document `PortCaps = []` only in `//!` comments without a top-level `PortCaps = [];` declaration. |
| Security / Protocol / RC Findings | **3 High, 8 Medium, 5 Low** | High: WebSocket upgrade CRLF/header injection (`websocket.zed:390-399`), HTTP/1.1 request-line space/CTL injection (`http1.zed:375-398` + `url.zed:214-221`), HTTP/1.1 parser smuggling/missing `Host` + duplicate response `Content-Length` (`http1.zed`, `conn.zed`). Medium: SSRF IPv4-mapped IPv6 bypass (`ip_addr.zed:383-391`), uncompressed body sent with `Content-Encoding: gzip/deflate` (`http_arena_server.zed:327-332`, `endpoints.zed:190-203`), unbounded `rx_buf`/`conns` growth, silent pipeline truncation, non-linear OS FD structs (`socket_types.zed:152-170`), and `AF_UNIX` path validation bypass. |

---

## 2. `s1_v25 check` Cleanliness Matrix

All 45 `.zed` files under `src/net/`, `src/net_server/`, and `src/http_arena_server/` were checked with `unset ZED_S1_VERIFY_LIVE_ZERO` and `s1_v25 check <file>`:

| Directory | Files | Pass | Fail | Warnings (`W_UNCALLED_TEST_FN`) | Warning Files |
|---|---:|---:|---:|---:|---|
| `src/net/` (production) | 14 | 14 | 0 | 0 | — |
| `src/net/tests/` | 11 | 11 | 0 | 24 | `dns_tests.zed` (1), `http1_tests.zed` (4), `http2_hpack_tests.zed` (4), `ip_addr_tests.zed` (4), `quic_v1_frames_tests.zed` (3), `socket_tests.zed` (2), `url_tests.zed` (3), `websocket_tests.zed` (3) |
| `src/net_server/` (production + driver + bench + test) | 7 | 7 | 0 | 0 | — |
| `src/net_server/tests/` | 1 | 1 | 0 | 4 | `net_server_coverage_tests.zed` (4) |
| `src/http_arena_server/` (all) | 12 | 12 | 0 | 0 | — |
| **Total** | **45** | **45** | **0** | **28** | **9 test files (0 production warnings)** |

All 28 warnings are `W_UNCALLED_TEST_FN` (zero-arg `test_*() -> bool` functions not wrapped in `test "..." { ... }` blocks). Zero type, borrow, totality, or RC errors occurred.

---

## 3. Capability Grants & `@foreign` Boundary Audit

`libzed/zed.manifest` grants network capability to four modules:
`src.net.dns_live: net; src.net.socket: net; src.net.socket_rt: net; src.net.socket_unix: net;`

| Module | Top-Level `PortCaps` | `zed.manifest` Grant | `@foreign` Symbols | Audit Status / Gap |
|---|---|---|---|---|
| `src/net/dns_live.zed` | `PortCaps = [#net];` (`:9`) | `net` | `s1_net_resolve_host_all`, `s1_net_resolve_reverse`, `s1_str_concat`, `s1_arr_concat`, `s1_rc_drop` (`:23-35`) | **Gap (Medium)**: `:5-6` documents reading `/etc/hosts` and `/etc/resolv.conf` inside `s1_net_resolve_host_all` without an explicit `#fs` capability or sandbox boundary. |
| `src/net/socket.zed` | `PortCaps = [#net];` (`:9`) | `net` | None (delegates to `socket_rt`, `dns_live`) | Matches manifest. |
| `src/net/socket_rt.zed` | `PortCaps = [#net];` (`:8`) | `net` | 22 symbols (`gn_mmap_buf`, `gn_munmap_buf`, `gn_sys6`, `gn_sys_retry`, `gn_parse_ip_addr`, `gn_encode_unix_addr`, `s1_rc_drop`, etc., `:12-75`) | **Gap (Medium)**: Raw syscall wrappers (`gn_sys6`, `gn_sys_retry`) and public `rt_unix_*` / `rt_tcp_*` functions bypass higher-level validation (`unix_path_is_valid`, SSRF checks). |
| `src/net/socket_unix.zed` | `PortCaps = [#net];` (`:8`) | `net` | None (delegates to `socket_rt`) | Matches manifest; note `AF_UNIX` binds/connects create/access filesystem socket nodes under `#net` (no `#fs` confinement). |
| `src/net/tests/net_live_rtg_tests.zed` | `PortCaps = [#net];` (`:10`) | **Missing** | `gn_sys6` (`:43`), `s1_bytes_borrowed_ptr` (`:46`) | **Gap (Low)**: Live test declares `PortCaps = [#net]` and raw `@foreign` syscalls without a `zed.manifest` grant entry. |
| `src/net/dns.zed` (`:4`), `src/net/socket_types.zed` (`:7`) | `PortCaps = [];` | None needed | None | Explicit empty capability declaration (model pattern). |
| Remaining 24 pure production/driver modules (`http1`, `http1_wire`, `http2_hpack`, `ip_addr`, `ip_wire`, `quic_v1_frames`, `url`, `websocket`, all `net_server/*`, all `http_arena_server/*`) | **Omitted** (only in `//!` comment) | None needed | None | **Gap (Low)**: Add explicit top-level `PortCaps = [];` so capability purity is compiler-enforced rather than comment-only. |

---

## 4. Taint Sinks, Taint Sources & Missing `@sanitizer` Boundaries

A full scan of all 45 files confirmed **0** occurrences of `with taint(...)`, `@sanitizer`, `#clean`, or `#untrusted`.

### 4.1 Unprotected Taint Sinks (Missing `with taint(#clean)`)

Every external network, DNS, Unix-socket, and HTTP/WebSocket wire-sink currently accepts raw untainted `Utf8String` / `[Http1Header]` inputs:

| Sink Category | File & Line(s) | Function(s) | Unchecked Parameter(s) | Risk |
|---|---|---|---|---|
| **HTTP Client URL / Method / Headers** | `src/net/socket.zed:422,443,447,450,454` | `http_exchange`, `http_get_with_headers`, `http_get`, `http_post_with_headers`, `http_post` | `method`, `url_raw`, `headers`, `content_type` | SSRF, request-line / header injection |
| **HTTP/1.1 Wire Encoders** | `src/net/http1.zed:375,402` | `http1_encode_request`, `http1_encode_response` | `req.method`, `req.target`, `req.version`, `req.headers`, `resp.reason`, `resp.headers` | Request-line injection, response splitting, CL/TE smuggling |
| **WebSocket Upgrade Builder** | `src/net/websocket.zed:390,402` | `ws_upgrade_request`, `ws_upgrade_response` | `host`, `path`, `sec_ws_key` | Direct CRLF / HTTP header injection |
| **TCP / UDP Connect & Send** | `src/net/socket.zed:87,140,259,270,285` | `tcp_listener_bind`, `tcp_stream_connect`, `udp_socket_bind`, `udp_socket_send_to`, `udp_socket_send_to_bytes` | `addr`, `host_port`, `peer` | SSRF (arbitrary internal/metadata IP), bind hijacking |
| **Low-Level RT Socket Bridge** | `src/net/socket_rt.zed:281,284,287,290,293,416,423` | `rt_tcp_listen`, `rt_tcp_connect`, `rt_udp_bind`, `rt_unix_listen`, `rt_unix_connect`, `rt_udp_send_to`, `rt_udp_send_to_bytes` | `addr`, `path`, `peer` | Public unchecked bypass of `socket.zed`/`socket_unix.zed` |
| **AF_UNIX Socket Paths** | `src/net/socket_unix.zed:65,108` | `unix_listener_bind`, `unix_stream_connect` | `path` | Arbitrary local Unix socket connect/bind (`../` traversal) |
| **Live DNS Queries** | `src/net/dns_live.zed:72,83,92,95,102,115,123,126,129`; `src/net/socket.zed:363` | `resolve_strings`, `resolve`, `resolve_all`, `resolve_primary`, `resolve_reverse`, `resolve_with_fallback`, `dns_resolve*`, `resolve_host` | `host`, `ip` | DNS exfiltration via attacker-controlled subdomains, SSRF target resolution |
| **Server Response Wire Serializer** | `src/net_server/conn.zed:473` | `format_http1_response` | `resp.headers` | Duplicate `Content-Length`/`Connection` or NUL/CTL injection |
| **Static Asset & Upload Path Sinks** | `src/net_server/router_static.zed:224,285`; `src/http_arena_server/endpoints.zed:238,264` | `serve_static_asset`, `parse_multipart_upload`, `handle_static`, `handle_upload` | `req_path`, `boundary`, `rel`, `X-Upload-Name` | Path traversal if callers bypass `confine_static_path` |

### 4.2 Untagged Taint Sources (Missing `with taint(#untrusted)`)

Because `socket_rt.zed` and `dns_live.zed` perform raw `@foreign("c", ...)` syscalls rather than compiler-tracked port reads, the static taint analyzer does not automatically mark their outputs as `#untrusted`:
- `src/net/socket_rt.zed:316` (`rt_tcp_recv`), `:336` (`rt_tcp_recv_bytes`), `:364` (`rt_peer_addr`), `:430` (`rt_udp_recv_from`), `:462` (`rt_udp_recv_from_bytes`).
- `src/net/socket.zed:171,182,193,205,297,310` (`tcp_stream_recv*`, `udp_socket_recv_from*`).
- `src/net/dns_live.zed:102-112` (`resolve_reverse` / `dns_resolve_reverse`): returns attacker-controlled DNS PTR hostname strings without tainting or validating against hostname/control-char rules.

### 4.3 Missing `@sanitizer` Boundaries

The following pure validators/normalizers should be promoted to `@sanitizer` functions returning `with taint(#clean)` (after closing the validation gaps in Section 5):
- `src/net/url.zed`: `url_parse` (`:314`), `url_normalize_path` (`:394`), `percent_encode` (`:75`), `percent_encode_path` (`:86`).
- `src/net/ip_addr.zed`: `parse_ipv4` (`:120`), `parse_ipv6` (`:189`), `parse_ip` (`:220`), `parse_socket_addr` (`:253`), `parse_host_port` (`:268`).
- `src/net/dns.zed`: `dns_is_valid_hostname` (`:47`), `dns_normalize_name` (`:80`).
- `src/net/http1_wire.zed`: `h1_valid_hdr_name` (`:80`), `h1_has_crlf` (`:70`).
- `src/net/socket_types.zed`: `unix_path_is_valid` (`:241`).
- `src/net_server/router_static.zed`: `confine_static_path` (`:161`).

---

## 5. Concrete Security, Protocol, DoS & RC/FD Findings

### High Severity

#### [H-1] WebSocket Upgrade Request Direct CRLF / HTTP Header Injection
- **Location**: `src/net/websocket.zed:390-399` (`ws_upgrade_request`), `:402-405` (`ws_upgrade_response`).
- **Details**: `ws_upgrade_request(host, path, sec_ws_key)` concatenates `path`, `host`, and `sec_ws_key` directly into an HTTP/1.1 `GET` upgrade frame (`"GET " ++ path ++ " HTTP/1.1\r\nHost: " ++ host ++ ... ++ "Sec-WebSocket-Key: " ++ sec_ws_key ++ "\r\n\r\n"`) with **zero validation** for `\r`, `\n`, `\0`, spaces, or control bytes and no `with taint(#clean)`. Any untrusted `path`, `host`, or `sec_ws_key` can inject arbitrary headers or smuggle pipelined HTTP requests. `ws_upgrade_response` (`:402-405`) hashes `sec_ws_key` with SHA-1+Base64 (preventing direct output injection) but does not validate that `sec_ws_key` is a valid 16-byte Base64 RFC 6455 key.
- **Fix**: Require `with taint(#clean)` on `host`, `path`, `sec_ws_key`; reject CR/LF/NUL/CTL and spaces in `path`/`host`; enforce RFC 6455 Base64 24-char format on `sec_ws_key`, returning `Utf8String | WsError`.

#### [H-2] HTTP/1.1 Request-Line Injection via Unchecked Spaces & Control Bytes
- **Location**: `src/net/http1.zed:375-398` (`http1_encode_request`), `src/net/url.zed:214-221,341-342` (`has_ctl`, `url_parse`), `src/net/socket_types.zed:271-284` (`http_request_build`).
- **Details**: `url.zed:218` (`has_ctl`) rejects `b < 32 || b == 127` but **allows ASCII space (`0x20`)** in `path`, `query`, and `userinfo`. `http1_encode_request` (`http1.zed:377`) only calls `h1_has_crlf` (CR/LF/NUL, `http1_wire.zed:74`) and never rejects spaces, HTAB, or other CTLs in `method`, `target`, or `version`, nor validates `method` against RFC 9110 `tchar`. End-to-end, `http_get("http://example.com/a HTTP/1.1")` passes `url_parse` and `http1_encode_request` and emits a malformed/injected request line (`GET /a HTTP/1.1 HTTP/1.1\r\n`).
- **Fix**: Reject `0x20` (SP) in `url_parse` path/query (or percent-encode in `http_request_build`), validate `method` as strict RFC 9110 `tchar+`, reject SP/CTL in `target` and `version`, and restrict `version` to `"HTTP/1.1"` / `"HTTP/1.0"`.

#### [H-3] HTTP/1.1 Parser Smuggling, Missing Mandatory `Host`, & Duplicate Response Framing Headers
- **Location**: `src/net/http1.zed:176,194-199,275-277,290-293,375-425`; `src/net/http1_wire.zed:80-88`; `src/net_server/conn.zed:117-124,234-247,286-295,338,358-388,473-488`.
- **Details**:
  1. **Missing RFC 9112 §3.2 mandatory `Host` header**: Neither `http1_parse_request` (`http1.zed:290-313`) nor `parse_http1_request_at` (`conn.zed:358-388`) requires a single `Host` header for `HTTP/1.1` requests.
  2. **Permissive header names & unvalidated header values**: `h1_valid_hdr_name` (`http1_wire.zed:80-88`) and `valid_header_name` (`conn.zed:286-295`) only reject `b <= 32 || b >= 127` (or `b == 127`), allowing RFC 9110 delimiter characters (`()<>@,;:\"/[]?={}`) in header names (and `conn.zed:291` also allows non-ASCII bytes `>= 128`). Header values in `http1.zed:176` and `conn.zed:338` are not checked for bare `\r`, `\n`, or `\0` bytes.
  3. **Duplicate `Content-Length` / `Transfer-Encoding` on response serialization**: `format_http1_response` (`conn.zed:473-488`) unconditionally appends `Content-Length` and `Connection` at `:486` without stripping or rejecting caller-provided `Content-Length`, `Transfer-Encoding`, or `Connection` in `resp.headers`; `http1_encode_request` (`http1.zed:380-384`) and `http1_encode_response` (`http1.zed:407-411`) similarly do not reject conflicting CL+TE or mismatched CL headers.
  4. **Unbounded chunk-size line & EOF body**: `http1_decode_chunked` (`http1.zed:194-199`) and `decode_chunked_body` (`conn.zed:234-247`) omit `eol - pos > max_line` checks on chunk-size lines; `http1_parse_response_eof` (`http1.zed:275-277`) omits the `H1_LIM[#maxBody]` cap when invoked directly.
- **Fix**: Enforce RFC 9110 `tchar` in header names and methods, reject CTL/NUL/bare CR/LF in header values, require `header_count_ci(hdrs, "Host") == 1` for `HTTP/1.1`, strip/reject caller-supplied framing headers in encoders, and bound chunk-size lines and EOF bodies.

---

### Medium Severity

#### [M-1] SSRF Filter Bypass via IPv4-Mapped IPv6 Addresses & Missing Default SSRF Guard
- **Location**: `src/net/ip_addr.zed:383-426` (`ipv6_is_loopback`, `ipv6_is_unspecified`, `ipv6_is_link_local`, `ipv6_is_private`, `ip_is_private`), `src/net/socket.zed:140-151,422-440` (`tcp_stream_connect`, `http_exchange`).
- **Details**: `ipv6_is_private` (`ip_addr.zed:406-407`) checks `ipv6_to_ipv4_mapped(a)` against `ipv4_is_private`, **but `ipv6_is_loopback` (`:383`), `ipv6_is_unspecified` (`:385`), and `ipv6_is_link_local` (`:391`) do not unwrap IPv4-mapped IPv6 addresses**. Consequently, `::ffff:127.0.0.1` (loopback), `::ffff:169.254.169.254` (cloud IMDS link-local), and `::ffff:0.0.0.0` (unspecified) return `false` for `ip_is_loopback`, `ip_is_link_local`, and `ip_is_unspecified`. Additionally, `ip_is_private` excludes CGNAT (`100.64.0.0/10`, `ipv4_is_cgnat`), and `tcp_stream_connect` / `http_exchange` perform no SSRF destination check on resolved IPs.
- **Fix**: Unwrap `ipv6_to_ipv4_mapped` in `ipv6_is_loopback`, `ipv6_is_link_local`, and `ipv6_is_unspecified`; provide an `ip_is_globally_routable` predicate and enforce it by default (or via policy flag) in `http_exchange` / `tcp_stream_connect`.

#### [M-2] Protocol Corruption: `Content-Encoding: gzip` / `deflate` Emitted with Uncompressed Body
- **Location**: `src/net_server/http_arena_server.zed:327-332` (`handle_static_route`), `src/http_arena_server/endpoints.zed:190-203` (`apply_content_encoding`).
- **Details**: Both handlers negotiate `gzip` or `deflate` from `Accept-Encoding` and emit `Content-Encoding: gzip` (or `deflate`), **but return the raw uncompressed `body: r.body` / `body: resp.body`**. In `endpoints.zed:194-195`, the server actually allocates and runs `wrap_gzip_rfc1952` / `wrap_deflate_rfc1950`, records only `.len` in `X-Encoded-Bytes`, discards the compressed payload, and sends plaintext under `Content-Encoding: gzip`. Any RFC-compliant HTTP client attempting decompression will fail.
- **Fix**: Either emit the compressed bytes (`Bytes` wire body) or advertise `Content-Encoding: identity` until binary `Bytes` bodies are wired through `HttpResponse`.

#### [M-3] Non-Linear OS File Descriptor Structs (FD Leak & Use-After-Close Hazard)
- **Location**: `src/net/socket_types.zed:152-170` (`TcpListener`, `TcpStream`, `UdpSocket`, `UnixListener`, `UnixStream`).
- **Details**: All five socket handle structs are plain value-copied structs holding `fd: int` and `closed: bool` without `mustConsume` or `onAbort`. Dropping a handle leaks the OS FD; retaining an earlier value copy after calling `*_close(s)` leaves a live copy with `closed == false` pointing to a closed/reused kernel FD (use-after-close / cross-connection FD confusion).
- **Fix**: Mark socket handle types as linear (`mustConsume` with `onAbort` closing `fd`) or wrap FDs in an affine capability token so stale copies cannot be reused after close.

#### [M-4] Silent HTTP/1.1 Pipeline Truncation (Response Desynchronization)
- **Location**: `src/http_arena_server/shard_engine.zed:306,369-384` (`ingest_pipeline_batch`, `server_ingest_http`).
- **Details**: `conn_parse_pipeline` (`:370`) parses and consumes **all** pipelined requests from `rx_buf`, but `ingest_pipeline_batch` (`:306`) stops at `i < SHARD_CFG[#maxPipelineDepth]` (`16`), silently dropping requests `17..N` without returning error responses or closing the connection. Pipelined HTTP/1.1 clients will match responses to the wrong requests.
- **Fix**: Either pass `maxPipelineDepth` into `conn_parse_pipeline` so excess requests remain buffered in `rx_buf`, or fail closed with `429`/`400` and `keep_alive = false` when `reqs.len > maxPipelineDepth`.

#### [M-5] Unbounded Memory Growth in `conn_feed_bytes`, `srv.conns`, and `parse_multipart_upload`
- **Location**: `src/net_server/conn.zed:218-221` (`conn_feed_bytes`), `src/http_arena_server/shard_engine.zed:260` (`server_accept_conn`), `src/net_server/router_static.zed:291-356` (`parse_multipart_upload`).
- **Details**:
  1. `conn_feed_bytes` (`conn.zed:220`) concatenates `c.rx_buf ++ chunk` without enforcing `CONN_LIMITS[#maxRxBufBytes]`, allowing unbounded buffer growth before `conn_parse_pipeline` runs.
  2. `server_accept_conn` (`shard_engine.zed:260`) pushes new `ConnSlot` entries onto `srv.conns` forever without a max-connection cap or eviction of closed (`active == false`) slots.
  3. `parse_multipart_upload` (`router_static.zed:291-356`) imposes no cap on part count (`parts.len`), and if a `filename="` attribute lacks a closing quote (`:321-325`), `fname` silently collapses to `""` and bypasses `confine_static_path`.
- **Fix**: Enforce `maxRxBufBytes` inside `conn_feed_bytes`, cap/compact `srv.conns` on close/accept, cap multipart part count, and fail closed on malformed `filename=` attributes.

#### [M-6] `AF_UNIX` Path Traversal & Public Unchecked Bridge
- **Location**: `src/net/socket_types.zed:241-252` (`unix_path_is_valid`), `src/net/socket_rt.zed:290-293` (`rt_unix_listen`, `rt_unix_connect`).
- **Details**: `unix_path_is_valid` only checks `1..=107` bytes and absence of NUL (`0x00`), permitting `..` traversal segments and control characters (`\r`, `\n`, `\t`). Moreover, `rt_unix_listen` and `rt_unix_connect` in `socket_rt.zed:290-293` are public and bypass `unix_path_is_valid` entirely.
- **Fix**: Reject control bytes and `..` segments in `unix_path_is_valid`, tag it `@sanitizer`, and require `with taint(#clean)` on `unix_listener_bind`, `unix_stream_connect`, and `rt_unix_*`.

#### [M-7] Unvalidated `Url` Builders, Silent Userinfo Drop, & `parse_query_list` Error-Masking Bug
- **Location**: `src/net/url.zed:174-181` (`parse_query_list`), `:456-485` (`url_builder` / `url_with_*`); `src/net/socket_types.zed:271-274` (`http_request_build`).
- **Details**:
  1. `url_builder` and `url_with_*` (`url.zed:456-485`) perform zero validation (no CRLF/CTL check, no port `0..=65535` range check) yet produce a `Url` struct indistinguishable from a validated `url_parse` output.
  2. `http_request_build` (`socket_types.zed:271-274`) silently ignores `u.has_userinfo`, risking authority-confusion bugs on credential-bearing URLs (`http://trusted@evil/`).
  3. **Bug (`url.zed:174-181`)**: In `match (percent_decode_form(rk), percent_decode_form(rv))`, the fallback arm `(e, _)` only checks `e` (the key's result), so `#invalidUtf8` in a query **value** is misreported as `#invalidPercentEncoding`.
- **Fix**: Validate fields in `url_with_*` (or return `Url | UrlError`), reject `u.has_userinfo` in `http_request_build`, and inspect both tuple elements in `parse_query_list`.

#### [M-8] Unguarded Recursive Sentinels & Lost Shard State in Drivers
- **Location**: `src/http_arena_server/shard_engine.zed:397-408` (`loop_err_sentinel`, `bichan_err_sentinel`), `src/net_server/server_driver.zed:141-146` (`run_sharded_reactor`).
- **Details**:
  1. `loop_err_sentinel` (`:400`) and `bichan_err_sentinel` (`:407`) call themselves recursively with no termination bound if `el_new` / `bichan_new` ever returns an error, risking stack overflow and violating `--total` termination.
  2. `run_sharded_reactor` (`server_driver.zed:141`) passes `init_state` to every connection in `batch` and discards `ns.rows` at `:146`, silently losing all `/updates` mutations across the batch.
- **Fix**: Propagate typed errors instead of recursive sentinels; thread per-shard `ArenaServerState` across `batch` in `run_sharded_reactor`.

---

### Low Severity & Informational

#### [L-1] `QUIC` Stream `recv_bytes` Inflated by Overlapping/Retransmitted Frames
- **Location**: `src/net/quic_v1_frames.zed:411-442` (`quic_stream_on_data`).
- **Details**: Line `:423` computes `new_recv = s.recv_bytes + data_len` without deduplicating overlapping `[offset, offset + data_len)` intervals. Retransmitting an already-received frame inflates `recv_bytes` and can prematurely transition `state` to `#dataRecvd` (`:428`) while gaps remain.
- **Fix**: Track received byte intervals (or contiguous offset watermark + bounded out-of-order range set) before advancing `recv_bytes`.

#### [L-2] `HPACK` Missing HTTP/2 Header Validation & Incomplete Static Table
- **Location**: `src/net/http2_hpack.zed:144-164` (`hpack_static_entry`), `:467` (`hpack_decode_header_block`).
- **Details**: `hpack_decode_header_block` does not enforce RFC 9113 §8.2.1 rules (lowercase-only header names, no CR/LF/NUL in values, pseudo-header ordering/uniqueness). Additionally, `hpack_static_entry` only populates 14 of the 61 RFC 7541 Appendix A static entries (returning `#invalidIndex` for standard headers such as `authorization`, `cookie`, `content-length`, and `:status 404/500`).
- **Fix**: Complete all 61 static table entries and add an RFC 9113 header-list validator (tagged `@sanitizer`) after HPACK decoding.

#### [L-3] `DNS` Compression Pointer Unbounded Total Name Length
- **Location**: `src/net/dns.zed:169-226` (`decode_dns_name`).
- **Details**: `decode_dns_name` caps pointer jumps (`jumps <= 16`) but does not enforce `DNS_CFG[#maxName]` (`253` bytes) on the accumulated decoded hostname length across jumps, allowing crafted packets to produce names > 253 bytes.
- **Fix**: Reject `#nameTooLong` whenever accumulated decoded length exceeds `253` bytes inside the decode loop.

#### [L-4] `confine_static_path` Double-Encoding & Windows Drive-Letter Hardening
- **Location**: `src/net_server/router_static.zed:161-194` (`confine_static_path`).
- **Details**: `confine_static_path` rejects `..`, `.` segments, `\`, `//`, CTLs, and single-encoded `%2e`/`%2f`/`%5c`/`%00`, but does not reject `%25` (double-encoding if any downstream caller decodes) or `:` (Windows drive/ADS syntax), and lacks `@sanitizer` + `with taint(#clean)`.
- **Fix**: Reject `%` unconditionally (or decode-then-confine) and reject `:`; annotate as `@sanitizer` returning `Utf8String with taint(#clean) | SecurityError`.

#### [L-5] RC/Memory-Safety & `socket_rt.zed` FFI Audit Summary
- **Location**: `src/net/socket_rt.zed:126-147,154-489`, `src/net/dns_live.zed:40-57`.
- **Details**: All 11 `c_mmap_buf` allocations in `socket_rt.zed` are paired with `unmap_buf` on both success and error paths, and all `c_take_str` / `c_take_bytes` / `c_take_strs` FFI transfers pair ownership transfer with `drop_raw` / `drop_raw_nz` (`s1_rc_drop`). No double-free or mmap leak was found; however, each `take_str`/`take_bytes`/`take_owned_str_arr` incurs an extra `O(n)` copy via `s1_str_concat`/`s1_arr_concat` before dropping the original RC-1 allocation (performance/RC optimization opportunity).

---

## 6. Prioritized Remediation Roadmap

1. **P0 (Security)**: Fix `ws_upgrade_request` CRLF injection (`websocket.zed:390-399`), HTTP/1.1 request-line SP/CTL injection (`http1.zed:375-398`, `url.zed:218`), and HTTP/1.1 parser/encoder smuggling (`http1.zed`, `conn.zed:358-488`).
2. **P0 (Taint)**: Annotate all `@foreign` network/DNS receive APIs with `with taint(#untrusted)`, add `with taint(#clean)` to all URL/header/host/socket/Unix-path/DNS sinks, and mark validated parsers/confiners (`url_parse`, `parse_ip*`, `dns_normalize_name`, `confine_static_path`, `unix_path_is_valid`) as `@sanitizer`.
3. **P1 (Protocol & SSRF)**: Unwrap IPv4-mapped IPv6 addresses in `ip_addr.zed:383-391`, add default SSRF egress guards in `socket.zed`, fix `Content-Encoding` body mismatch (`http_arena_server.zed:327-332`, `endpoints.zed:190-203`), and fix silent pipeline truncation (`shard_engine.zed:306`).
4. **P1 (Resource & Capability Safety)**: Convert OS FD socket structs (`socket_types.zed:152-170`) to linear `mustConsume`/`onAbort` resources, bound `conn_feed_bytes`/`srv.conns`/`parse_multipart_upload`, add explicit `PortCaps = [];` to the 24 pure modules, and add `src.net.tests.net_live_rtg_tests` to `zed.manifest` (or remove raw `gn_sys6` from the test).
5. **P2 (Hygiene)**: Wrap the 28 `W_UNCALLED_TEST_FN` test functions in explicit `test "..." { ... }` blocks for a 0-warning `s1_v25 check` baseline.
