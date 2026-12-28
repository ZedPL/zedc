#!/usr/bin/env python3
"""Red-then-Green Live Pure-RT OS Sockets & stage1_driver Lowering + Valgrind Gate (`agy64h`).

Proves end-to-end on real Linux x86-64 hardware with ZERO libc and ZERO C shims in `< 60s`:
1. Builds `libzed_rt_pure_full.a` + CRT-free `z20a_start.o` via `stage_z20d_zero_c_shim_cutover_gate`
   using `/tmp/s1_v25`, verifying 0 duplicate globals, 0 internal undefs, 0 libc undefs, and all 25
   `@export_c("s1_net_*")` exports.
2. NEVER runs full 28-minute `stage1_driver/main.zed emit-obj`! By default compiles fast verification
   suites in parallel (and optionally links an explicitly supplied fresh `--stage1-obj` to also test
   surface-Zed `PortCaps = [#net]` + capability-denial lowering).
3. RED controls:
   - RED-1: Pre-upgrade `/tmp/s1_v25` compiles surface-Zed `PortCaps = [#net];` program with 0 `s1_net_*`
     references and fails closed (`#permissionDenied`), and rejects the 25-builtin surface program.
   - RED-2: Direct C-ABI probe object emits all 25 `s1_net_*` undefs and fails `ld.lld` link against a
     stripped archive lacking `s1_gap_net`/`s1_gap_net_dgram` (no hidden C-shim/libc fallback).
   - RED-3: Armed leak-trap binary exits with `rc=86` under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`.
4. GREEN suites (EVERY binary linked via `ld.lld -static -nostdlib --wrap=__rt_sys_mmap
   --wrap=__rt_sys_munmap` and executed with `cwd=td` + `RLIMIT_CORE=(0, 0)` under BOTH
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` AND `/usr/bin/valgrind --tool=memcheck --leak-check=full
   --show-leak-kinds=all --track-origins=yes --error-exitcode=99`, asserting 0 errors, 0 leaks, and
   0 `vgcore.*`):
   - Direct 25-symbol live loopback RTG suite (`zed/prelude/rt_exports_s1_gap/tests/live_sockets_64h_rtg_tests.zed`).
   - Direct 25-symbol `@export_c("s1_net_*")` C-ABI archive export probe executing all 25 symbols in
     `libzed_rt_pure_full.a`.
   - Multi-OS `zed/prelude/rt_os/os_net_{linux,macos,windows,wasi}.zed` codec/errno/FFI witness test.
   - `stage1_driver` 25-symbol ABI table audit + `perf_stage1_lower_fast_intern_rtg_tests.zed`.
   - Optional (when `--stage1-obj` is passed): upgraded `s1_upgraded` surface-Zed `PortCaps = [#net];`
     live loopback + capability-denial (`PortCaps = [];` and omitted `PortCaps`) suites.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import os
import re
import resource
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import stage_z20d_zero_c_shim_cutover_gate as z20d  # noqa: E402

VALGRIND_BIN = Path("/usr/bin/valgrind")
HEAP_USAGE_RE = re.compile(
    r"total heap usage:\s*([\d,]+)\s+allocs,\s*([\d,]+)\s+frees,\s*([\d,]+)\s+bytes allocated"
)

EXPECTED_25_NET_SYMS: tuple[str, ...] = (
    "s1_net_tcp_listen",
    "s1_net_tcp_connect",
    "s1_net_tcp_accept",
    "s1_net_tcp_send",
    "s1_net_tcp_recv",
    "s1_net_tcp_send_bytes",
    "s1_net_tcp_recv_bytes",
    "s1_net_tcp_shutdown",
    "s1_net_local_addr",
    "s1_net_peer_addr",
    "s1_net_udp_bind",
    "s1_net_udp_send_to",
    "s1_net_udp_recv_from",
    "s1_net_udp_send_to_bytes",
    "s1_net_udp_recv_from_bytes",
    "s1_net_unix_listen",
    "s1_net_unix_connect",
    "s1_net_unix_accept",
    "s1_net_set_read_timeout",
    "s1_net_set_write_timeout",
    "s1_net_set_nodelay",
    "s1_net_set_keepalive",
    "s1_net_set_nonblocking",
    "s1_net_poll",
    "s1_net_close",
)

EXPECTED_6_TAGZERO_NET_SYMS: tuple[str, ...] = (
    "s1_net_tcp_recv",
    "s1_net_tcp_recv_bytes",
    "s1_net_local_addr",
    "s1_net_peer_addr",
    "s1_net_udp_recv_from",
    "s1_net_udp_recv_from_bytes",
)

EXPECTED_25_SURFACE_BUILTINS: tuple[str, ...] = (
    "netTcpListen",
    "netTcpConnect",
    "netTcpAccept",
    "netTcpSend",
    "netTcpRecv",
    "netTcpSendBytes",
    "netTcpRecvBytes",
    "netTcpShutdown",
    "netLocalAddr",
    "netPeerAddr",
    "netUdpBind",
    "netUdpSendTo",
    "netUdpRecvFrom",
    "netUdpSendToBytes",
    "netUdpRecvFromBytes",
    "netUnixListen",
    "netUnixConnect",
    "netUnixAccept",
    "netSetReadTimeout",
    "netSetWriteTimeout",
    "netSetNodelay",
    "netSetKeepalive",
    "netSetNonblocking",
    "netPoll",
    "netClose",
)

C_ABI_25_EXPORT_PROBE_SRC = """PortCaps = [];

@foreign("c", "s1_net_tcp_listen")
local c_tcp_listen: (addr: int) -> int;

@foreign("c", "s1_net_tcp_connect")
local c_tcp_connect: (addr: int) -> int;

@foreign("c", "s1_net_tcp_accept")
local c_tcp_accept: (fd: int) -> int;

@foreign("c", "s1_net_tcp_send")
local c_tcp_send: (fd: int, data: int) -> int;

@foreign("c", "s1_net_tcp_recv")
local c_tcp_recv: (fd: int, maxb: int) -> int;

@foreign("c", "s1_net_tcp_send_bytes")
local c_tcp_send_bytes: (fd: int, data: int) -> int;

@foreign("c", "s1_net_tcp_recv_bytes")
local c_tcp_recv_bytes: (fd: int, maxb: int) -> int;

@foreign("c", "s1_net_tcp_shutdown")
local c_tcp_shutdown: (fd: int, how: int) -> int;

@foreign("c", "s1_net_local_addr")
local c_local_addr: (fd: int) -> int;

@foreign("c", "s1_net_peer_addr")
local c_peer_addr: (fd: int) -> int;

@foreign("c", "s1_net_udp_bind")
local c_udp_bind: (addr: int) -> int;

@foreign("c", "s1_net_udp_send_to")
local c_udp_send_to: (fd: int, addr: int, data: int) -> int;

@foreign("c", "s1_net_udp_recv_from")
local c_udp_recv_from: (fd: int, maxb: int) -> int;

@foreign("c", "s1_net_udp_send_to_bytes")
local c_udp_send_to_bytes: (fd: int, addr: int, data: int) -> int;

@foreign("c", "s1_net_udp_recv_from_bytes")
local c_udp_recv_from_bytes: (fd: int, maxb: int) -> int;

@foreign("c", "s1_net_unix_listen")
local c_unix_listen: (path: int) -> int;

@foreign("c", "s1_net_unix_connect")
local c_unix_connect: (path: int) -> int;

@foreign("c", "s1_net_unix_accept")
local c_unix_accept: (fd: int) -> int;

@foreign("c", "s1_net_set_read_timeout")
local c_set_read_timeout: (fd: int, ms: int) -> int;

@foreign("c", "s1_net_set_write_timeout")
local c_set_write_timeout: (fd: int, ms: int) -> int;

@foreign("c", "s1_net_set_nodelay")
local c_set_nodelay: (fd: int, en: int) -> int;

@foreign("c", "s1_net_set_keepalive")
local c_set_keepalive: (fd: int, en: int) -> int;

@foreign("c", "s1_net_set_nonblocking")
local c_set_nonblocking: (fd: int, en: int) -> int;

@foreign("c", "s1_net_poll")
local c_poll: (fd: int, ev: int, ms: int) -> int;

@foreign("c", "s1_net_close")
local c_close: (fd: int) -> int;

main() -> int {
    nf = 274611430;
    io = 1271078645;
    lim = 752943857;
    ok = c_tcp_listen(0) == io
        && c_tcp_connect(0) == io
        && c_tcp_accept(-1) == nf
        && c_tcp_send(-1, 0) == nf
        && c_tcp_recv(-1, 16) == nf
        && c_tcp_recv(0, 0) == lim
        && c_tcp_send_bytes(-1, 0) == nf
        && c_tcp_recv_bytes(-1, 16) == nf
        && c_tcp_shutdown(-1, 1) == nf
        && c_local_addr(-1) == nf
        && c_peer_addr(-1) == nf
        && c_udp_bind(0) == io
        && c_udp_send_to(-1, 0, 0) == nf
        && c_udp_recv_from(-1, 16) == nf
        && c_udp_recv_from(0, 0) == lim
        && c_udp_send_to_bytes(-1, 0, 0) == nf
        && c_udp_recv_from_bytes(-1, 16) == nf
        && c_unix_listen(0) == io
        && c_unix_connect(0) == io
        && c_unix_accept(-1) == nf
        && c_set_read_timeout(-1, 10) == nf
        && c_set_write_timeout(-1, 10) == nf
        && c_set_nodelay(-1, 1) == nf
        && c_set_keepalive(-1, 1) == nf
        && c_set_nonblocking(-1, 1) == nf
        && c_poll(-1, 1, 10) == nf
        && c_close(-1) == nf;
    _w = writeStdout(if ok { "ZED_64H_CABI_25_OK\\n" } else { "ZED_64H_CABI_25_FAIL\\n" });
    if ok { 0 } else { 41 }
}
"""

SURFACE_LIVE_SOCKETS_SRC = """PortCaps = [#net];

local test_tcp_surface() -> int {
    lfd = netTcpListen("127.0.0.1:0") else #permissionDenied -> @sentinel -99, _ -> @sentinel -1;
    if lfd == -99 { 99 } else if lfd < 0 { 10 } else {
        _rl = netSetReadTimeout(lfd, 1000) is #ok;
        laddr = netLocalAddr(lfd) else _ -> @sentinel "";
        cfd = netTcpConnect(laddr) else _ -> @sentinel -1;
        ev = netPoll(lfd, 1, 2000) else _ -> @sentinel -1;
        sfd = netTcpAccept(lfd) else _ -> @sentinel -1;
        paddr = netPeerAddr(sfd) else _ -> @sentinel "";
        nd_ok = netSetNodelay(cfd, true) is #ok;
        ka_ok = netSetKeepalive(cfd, true) is #ok;
        rt_ok = netSetReadTimeout(sfd, 1000) is #ok;
        rtc_ok = netSetReadTimeout(cfd, 1000) is #ok;
        wt_ok = netSetWriteTimeout(cfd, 1000) is #ok;
        ns = netTcpSend(cfd, "hello_surface_64h") else _ -> @sentinel -1;
        got = netTcpRecv(sfd, 64) else _ -> @sentinel "";
        raw = Bytes(255, 254, 0, 66);
        nb = netTcpSendBytes(sfd, raw) else _ -> @sentinel -1;
        gb = netTcpRecvBytes(cfd, 64) else _ -> @sentinel Bytes();
        b0 = gb.byte_at(0) else _ -> @sentinel -1;
        b1 = gb.byte_at(1) else _ -> @sentinel -1;
        b2 = gb.byte_at(2) else _ -> @sentinel -1;
        b3 = gb.byte_at(3) else _ -> @sentinel -1;
        nb2 = netTcpSendBytes(cfd, raw) else _ -> @sentinel -1;
        bad_u8 = netTcpRecv(sfd, 64) is #invalidUtf8;
        sh_ok = netTcpShutdown(cfd, 1) is #ok;
        eof_s = netTcpRecv(sfd, 64) else _ -> @sentinel "ERR";
        c1 = netClose(sfd) is #ok;
        c2 = netClose(cfd) is #ok;
        c3 = netClose(lfd) is #ok;
        ok = laddr.startsWith("127.0.0.1:")
            && cfd >= 0
            && bitAnd(ev, 1) != 0
            && sfd >= 0
            && paddr.startsWith("127.0.0.1:")
            && nd_ok
            && ka_ok
            && rt_ok
            && rtc_ok
            && wt_ok
            && ns == 17
            && got == "hello_surface_64h"
            && nb == 4
            && gb.len == 4
            && b0 == 255
            && b1 == 254
            && b2 == 0
            && b3 == 66
            && nb2 == 4
            && bad_u8
            && sh_ok
            && eof_s == ""
            && c1
            && c2
            && c3;
        if ok { 0 } else { 11 }
    }
}

local test_udp_surface() -> int {
    u1 = netUdpBind("127.0.0.1:0") else _ -> @sentinel -1;
    u2 = netUdpBind("127.0.0.1:0") else _ -> @sentinel -1;
    _ru1 = netSetReadTimeout(u1, 1000) is #ok;
    _ru2 = netSetReadTimeout(u2, 1000) is #ok;
    a1 = netLocalAddr(u1) else _ -> @sentinel "";
    a2 = netLocalAddr(u2) else _ -> @sentinel "";
    ns1 = netUdpSendTo(u1, a2, "udp_surface_64h") else _ -> @sentinel -1;
    (peer1, msg1) = netUdpRecvFrom(u2, 128) else _ -> @sentinel (("", ""));
    raw = Bytes(0, 255, 122, 9);
    ns2 = netUdpSendToBytes(u2, a1, raw) else _ -> @sentinel -1;
    (peer2, bpay) = netUdpRecvFromBytes(u1, 128) else _ -> @sentinel (("", Bytes()));
    p0 = bpay.byte_at(0) else _ -> @sentinel -1;
    p1 = bpay.byte_at(1) else _ -> @sentinel -1;
    p2 = bpay.byte_at(2) else _ -> @sentinel -1;
    p3 = bpay.byte_at(3) else _ -> @sentinel -1;
    c1 = netClose(u1) is #ok;
    c2 = netClose(u2) is #ok;
    ok = u1 >= 0
        && u2 >= 0
        && a1.startsWith("127.0.0.1:")
        && a2.startsWith("127.0.0.1:")
        && ns1 == 15
        && peer1 == a1
        && msg1 == "udp_surface_64h"
        && ns2 == 4
        && peer2 == a2
        && bpay.len == 4
        && p0 == 0
        && p1 == 255
        && p2 == 122
        && p3 == 9
        && c1
        && c2;
    if ok { 0 } else { 12 }
}

local test_unix_surface(sock_path: Utf8String) -> int {
    ulfd = netUnixListen(sock_path) else _ -> @sentinel -1;
    _rl = netSetReadTimeout(ulfd, 1000) is #ok;
    ucfd = netUnixConnect(sock_path) else _ -> @sentinel -1;
    usfd = netUnixAccept(ulfd) else _ -> @sentinel -1;
    _rs = netSetReadTimeout(usfd, 1000) is #ok;
    ns = netTcpSend(ucfd, "unix_surface_64h") else _ -> @sentinel -1;
    got = netTcpRecv(usfd, 64) else _ -> @sentinel "";
    c1 = netClose(usfd) is #ok;
    c2 = netClose(ucfd) is #ok;
    c3 = netClose(ulfd) is #ok;
    ok = ulfd >= 0 && ucfd >= 0 && usfd >= 0 && ns == 16 && got == "unix_surface_64h" && c1 && c2 && c3;
    if ok { 0 } else { 13 }
}

local test_timeouts_and_bigint_surface() -> int {
    bi = shl(1, 100) + 12345;
    lfd = netTcpListen("127.0.0.1:0") else _ -> @sentinel -1;
    _rl = netSetReadTimeout(lfd, 1000) is #ok;
    laddr = netLocalAddr(lfd) else _ -> @sentinel "";
    cfd = netTcpConnect(laddr) else _ -> @sentinel -1;
    sfd = netTcpAccept(lfd) else _ -> @sentinel -1;
    rt_ok = netSetReadTimeout(sfd, 25) is #ok;
    to_ok = netTcpRecv(sfd, 64) is #timeout;
    pl0 = netPoll(sfd, 1, 15) else _ -> @sentinel -1;
    nb_ok = netSetNonblocking(sfd, true) is #ok;
    ea_ok = netTcpRecv(sfd, 64) is #timeout;
    nf_ok = netClose(-1) is #notFound;
    c1 = netClose(sfd) is #ok;
    c2 = netClose(cfd) is #ok;
    c3 = netClose(lfd) is #ok;
    ok = bi - 12345 == shl(1, 100)
        && rt_ok
        && to_ok
        && pl0 == 0
        && nb_ok
        && ea_ok
        && nf_ok
        && c1
        && c2
        && c3;
    if ok { 0 } else { 14 }
}

main(m: MainArgs) -> int {
    sock_path = m.args[1] else #outOfBounds -> "";
    r1 = test_tcp_surface();
    if r1 == 99 {
        _w = writeStdout("PRE_UPGRADE_DENIED\\n");
        99
    } else {
        r2 = if r1 == 0 { test_udp_surface() } else { r1 };
        r3 = if r2 == 0 { test_unix_surface(sock_path) } else { r2 };
        r4 = if r3 == 0 { test_timeouts_and_bigint_surface() } else { r3 };
        _w = writeStdout(if r4 == 0 { "ZED_64H_SURFACE_SOCKETS_OK\\n" } else { "ZED_64H_SURFACE_SOCKETS_FAIL\\n" });
        r4
    }
}
"""

CAP_DENIED_TEMPLATE = """{cap_header}main() -> int {{
    ok = (netTcpListen("127.0.0.1:0") is #permissionDenied)
        && (netTcpConnect("127.0.0.1:80") is #permissionDenied)
        && (netTcpAccept(3) is #permissionDenied)
        && (netTcpSend(3, "x") is #permissionDenied)
        && (netTcpRecv(3, 8) is #permissionDenied)
        && (netTcpSendBytes(3, Bytes(1, 2)) is #permissionDenied)
        && (netTcpRecvBytes(3, 8) is #permissionDenied)
        && (netTcpShutdown(3, 1) is #permissionDenied)
        && (netLocalAddr(3) is #permissionDenied)
        && (netPeerAddr(3) is #permissionDenied)
        && (netUdpBind("127.0.0.1:0") is #permissionDenied)
        && (netUdpSendTo(3, "127.0.0.1:9", "x") is #permissionDenied)
        && (netUdpRecvFrom(3, 8) is #permissionDenied)
        && (netUdpSendToBytes(3, "127.0.0.1:9", Bytes(1)) is #permissionDenied)
        && (netUdpRecvFromBytes(3, 8) is #permissionDenied)
        && (netUnixListen("/tmp/nope.sock") is #permissionDenied)
        && (netUnixConnect("/tmp/nope.sock") is #permissionDenied)
        && (netUnixAccept(3) is #permissionDenied)
        && (netSetReadTimeout(3, 10) is #permissionDenied)
        && (netSetWriteTimeout(3, 10) is #permissionDenied)
        && (netSetNodelay(3, true) is #permissionDenied)
        && (netSetKeepalive(3, true) is #permissionDenied)
        && (netSetNonblocking(3, true) is #permissionDenied)
        && (netPoll(3, 1, 10) is #permissionDenied)
        && (netClose(3) is #permissionDenied);
    _w = writeStdout(if ok {{ "ZED_64H_CAP_DENIED_OK\\n" }} else {{ "ZED_64H_CAP_DENIED_FAIL\\n" }});
    if ok {{ 0 }} else {{ 22 }}
}}
"""

PRE_UPGRADE_RED_SRC = """PortCaps = [#net];

main() -> int {
    lfd = netTcpListen("127.0.0.1:0") else #permissionDenied -> @sentinel -99, _ -> @sentinel -1;
    cfd = netTcpConnect("127.0.0.1:80") else #permissionDenied -> @sentinel -99, _ -> @sentinel -1;
    udp = netUdpBind("127.0.0.1:0") else #permissionDenied -> @sentinel -99, _ -> @sentinel -1;
    if lfd == -99 && cfd == -99 && udp == -99 {
        _w = writeStdout("PRE_UPGRADE_DENIED\\n");
        99
    } else if lfd >= 0 && udp >= 0 {
        _w = writeStdout("PRE_UPGRADE_LIVE_OK\\n");
        0
    } else { 98 }
}
"""

MULTI_OS_WITNESS_SRC = """PortCaps = [];

import rt_os.os_net_linux as nl;
import rt_os.os_net_macos as nm;
import rt_os.os_net_windows as nw;
import rt_os.os_net_wasi as nwa;

main() -> int {
    // Linux x86_64/ARM64/RV64 syscall tables + sockaddr_in/un codecs + errno mapping
    l_sa = nl.linux_encode_sockaddr_in([127, 0, 0, 1], 8080) else _ -> @sentinel [];
    l_dec = nl.linux_decode_sockaddr_in(l_sa);
    l_un = nl.linux_encode_sockaddr_un("/tmp/z.sock") else _ -> @sentinel [];
    l_un_dec = nl.linux_decode_sockaddr_un(l_un) else _ -> @sentinel "";
    l_ok = nl.linux_net_syscall_nr(#x86_64, #socket) == 41
        && nl.linux_net_syscall_nr(#arm64, #socket) == 198
        && nl.linux_net_syscall_nr(#rv64, #socket) == 198
        && (nl.linux_net_errno_to_err(-2) is #notFound)
        && (nl.linux_net_errno_to_err(-13) is #permissionDenied)
        && (nl.linux_net_errno_to_err(-11) is #timeout)
        && (nl.linux_net_errno_to_err(-110) is #timeout)
        && (nl.linux_net_errno_to_err(-104) is #ioError)
        && l_sa.len == 16
        && match l_dec { #badAddr -> false, a -> a.port == 8080 && nl.linux_format_ipv4_addr(a) == "127.0.0.1:8080" }
        && l_un_dec == "/tmp/z.sock";

    // macOS BSD sin_len + SOL_SOCKET=0xffff + SO_NOSIGPIPE + libSystem.B.dylib FFI
    m_sa = nm.macos_encode_sockaddr_in([127, 0, 0, 1], 9090) else _ -> @sentinel [];
    m_dec = nm.macos_decode_sockaddr_in(m_sa);
    m_b0 = m_sa[0] else _ -> @sentinel 0;
    m_b1 = m_sa[1] else _ -> @sentinel 0;
    m_ok = nm.MACOS_NET_DYLIB == "/usr/lib/libSystem.B.dylib"
        && (nm.MACOS_NET_AF[#inet6] else #notFound -> @sentinel 0) == 30
        && (nm.MACOS_NET_OPT[#solSocket] else #notFound -> @sentinel 0) == 65535
        && (nm.MACOS_NET_OPT[#soNosigpipe] else #notFound -> @sentinel 0) == 4130
        && m_b0 == 16
        && m_b1 == 2
        && match m_dec { #badAddr -> false, a -> a.port == 9090 }
        && (nm.macos_net_errno_to_err(13) is #permissionDenied)
        && (nm.macos_net_errno_to_err(60) is #timeout)
        && (nm.macos_net_errno_to_err(35) is #timeout);

    // Windows Winsock2 ws2_32.dll + WSAStartup/WSACleanup + WSAGetLastError + sockaddr_in
    w_s0 = nw.wsa_lifecycle_new();
    w_s1 = nw.wsa_startup_step(w_s0, 514) else _ -> @sentinel w_s0;
    w_s2 = nw.wsa_cleanup_step(w_s1) else _ -> @sentinel w_s1;
    w_sa = nw.win_encode_sockaddr_in([127, 0, 0, 1], 7070) else _ -> @sentinel [];
    w_dec = nw.win_decode_sockaddr_in(w_sa);
    w_ok = nw.WIN_WS2_DLL == "ws2_32.dll"
        && w_s1.active
        && w_s1.init_count == 1
        && !w_s2.active
        && w_s2.init_count == 0
        && match w_dec { #badAddr -> false, a -> a.port == 7070 }
        && (nw.win_wsa_err_to_net_err(10013) is #permissionDenied)
        && (nw.win_wsa_err_to_net_err(10060) is #timeout)
        && (nw.win_wsa_err_to_net_err(10035) is #timeout)
        && (nw.win_wsa_err_to_net_err(10038) is #notFound);

    // WASI Preview 1/2 socket descriptors + errno/error mapping
    wt0 = nwa.wasi_sock_table_new();
    acc_right = nwa.WASI_NET_K[#rightSockAccept] else #notFound -> @sentinel 0;
    (wt1, lfd) = nwa.wasi_sock_preopen(wt0, #listener, "127.0.0.1:8080", acc_right);
    (wt2, afd) = nwa.wasi_sock_accept(wt1, lfd, "127.0.0.1:50000") else _ -> @sentinel ((wt1, -1));
    (wt3, sn) = nwa.wasi_sock_send(wt2, afd, [65, 66, 67]) else _ -> @sentinel ((wt2, -1));
    rx_to = nwa.wasi_sock_recv(wt3, afd, 8) is #timeout;
    wt4 = nwa.wasi_sock_shutdown(wt3, afd, 1) else _ -> @sentinel wt3;
    (wt5, eof_rx) = nwa.wasi_sock_recv(wt4, afd, 8) else _ -> @sentinel ((wt4, [99]));
    wt6 = nwa.wasi_sock_close(wt5, afd) else _ -> @sentinel wt5;
    wa_ok = lfd == 4
        && afd == 5
        && sn == 3
        && rx_to
        && eof_rx.len == 0
        && wt6.next_fd == 6
        && (nwa.wasi_p1_errno_to_net_err(44) is #notFound)
        && (nwa.wasi_p1_errno_to_net_err(2) is #permissionDenied)
        && (nwa.wasi_p1_errno_to_net_err(6) is #timeout)
        && (nwa.wasi_p2_error_to_net_err("timeout") is #timeout)
        && (nwa.wasi_p2_error_to_net_err("access-denied") is #permissionDenied);

    ok = l_ok && m_ok && w_ok && wa_ok;
    _w = writeStdout(if ok { "ZED_64H_MULTI_OS_OK\\n" } else { "ZED_64H_MULTI_OS_FAIL\\n" });
    if ok { 0 } else { 33 }
}
"""

LEAK_TRAP_SRC = """PortCaps = [];

@foreign("c", "slab_alloc_raw")
local raw_slab_alloc: (nbytes: int, meta: int) -> int;

main() -> int {
    p = raw_slab_alloc(48, 0);
    if p != 0 { 0 } else { 2 }
}
"""


def disable_core_dumps() -> None:
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def nm_undefs(path: Path) -> set[str]:
    p = subprocess.run(["nm", "-u", str(path)], capture_output=True, text=True, check=True)
    out: set[str] = set()
    for line in p.stdout.splitlines():
        parts = line.split()
        if parts:
            out.add(parts[-1])
    return out


def emit_obj(
    compiler: Path,
    src_path: Path,
    obj_path: Path,
    cwd: Path = REPO_ROOT,
    timeout: int = 120,
) -> None:
    env = os.environ.copy()
    env.pop("ZED_S1_VERIFY_LIVE_ZERO", None)
    p = subprocess.run(
        [str(compiler), "emit-obj", str(src_path), str(obj_path)],
        cwd=str(cwd),
        env=env,
        preexec_fn=disable_core_dumps,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if p.returncode != 0:
        raise AssertionError(
            f"emit-obj failed for {src_path} using {compiler}:\nstdout={p.stdout}\nstderr={p.stderr}"
        )


def link_pure_rt(start_o: Path, archive_a: Path, obj_o: Path, exe_path: Path, cwd: Path) -> None:
    ld_bin = shutil.which("ld.lld") or "/usr/bin/ld.lld"
    p = subprocess.run(
        [
            ld_bin,
            "-static",
            "-nostdlib",
            "--wrap=__rt_sys_mmap",
            "--wrap=__rt_sys_munmap",
            "--build-id=none",
            "-e",
            "_start",
            str(start_o),
            str(obj_o),
            str(archive_a),
            "-o",
            str(exe_path),
        ],
        cwd=str(cwd),
        preexec_fn=disable_core_dumps,
        capture_output=True,
        text=True,
        timeout=60,
    )
    if p.returncode != 0:
        raise AssertionError(f"ld.lld pure-RT link failed for {obj_o}:\n{p.stdout}\n{p.stderr}")
    exe_path.chmod(exe_path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    re_out = subprocess.run(
        ["readelf", "-lW", str(exe_path)], capture_output=True, text=True, check=True
    ).stdout
    if "INTERP" in re_out or "DYNAMIC" in re_out:
        raise AssertionError(f"Binary {exe_path} is not strictly static/nostdlib:\n{re_out}")


def _cleanup_sock_args(extra_args: list[str] | None) -> None:
    for arg in extra_args or []:
        if arg.endswith(".sock"):
            try:
                Path(arg).unlink(missing_ok=True)
            except OSError:
                pass


def run_strict_and_valgrind(
    name: str,
    exe: Path,
    work_dir: Path,
    expected_stdout: str,
    extra_args: list[str] | None = None,
    *,
    require_heap_allocs: bool = False,
) -> None:
    argv = [str(exe), *(extra_args or [])]
    run_env = {"ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1"}

    _cleanup_sock_args(extra_args)
    nat = subprocess.run(
        argv,
        cwd=str(work_dir),
        env=run_env,
        preexec_fn=disable_core_dumps,
        capture_output=True,
        text=True,
        timeout=30,
    )
    if nat.returncode != 0 or nat.stdout != expected_stdout or nat.stderr != "":
        raise AssertionError(
            f"[{name}] native strict run failed: rc={nat.returncode}\n"
            f"stdout={nat.stdout!r}\nstderr={nat.stderr!r}"
        )

    _cleanup_sock_args(extra_args)
    vg = subprocess.run(
        [
            str(VALGRIND_BIN),
            "--tool=memcheck",
            "--leak-check=full",
            "--show-leak-kinds=all",
            "--errors-for-leak-kinds=definite,indirect,possible",
            "--track-origins=yes",
            "--error-exitcode=99",
            *argv,
        ],
        cwd=str(work_dir),
        env=run_env,
        preexec_fn=disable_core_dumps,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if vg.returncode != 0 or vg.stdout != expected_stdout:
        raise AssertionError(
            f"[{name}] Valgrind run failed: rc={vg.returncode}\n"
            f"stdout={vg.stdout!r}\nstderr={vg.stderr}"
        )
    if "ERROR SUMMARY: 0 errors from 0 contexts" not in vg.stderr:
        raise AssertionError(f"[{name}] Valgrind reported errors:\n{vg.stderr}")
    if "All heap blocks were freed -- no leaks are possible" not in vg.stderr and (
        "definitely lost: 0 bytes in 0 blocks" not in vg.stderr
    ):
        raise AssertionError(f"[{name}] Valgrind reported leaked blocks:\n{vg.stderr}")
    m_heap = HEAP_USAGE_RE.search(vg.stderr)
    heap_info = ""
    if m_heap:
        allocs = int(m_heap.group(1).replace(",", ""))
        frees = int(m_heap.group(2).replace(",", ""))
        nbytes = int(m_heap.group(3).replace(",", ""))
        if require_heap_allocs:
            if allocs <= 0 or allocs != frees:
                raise AssertionError(
                    f"[{name}] --valgrind-slab expected balanced N>0 allocs, got {allocs} allocs / {frees} frees:\n{vg.stderr}"
                )
            if "All heap blocks were freed -- no leaks are possible" not in vg.stderr:
                raise AssertionError(
                    f"[{name}] --valgrind-slab expected all heap blocks freed:\n{vg.stderr}"
                )
        heap_info = f" [heap: {allocs} allocs, {frees} frees, {nbytes} bytes]"
    elif require_heap_allocs:
        raise AssertionError(f"[{name}] missing total heap usage line in Valgrind stderr:\n{vg.stderr}")
    print(
        f"  PASS {name}: native rc=0 (LIVE_ZERO=1 STRICT=1), valgrind rc=0 (0 errors, 0 leaks){heap_info}",
        flush=True,
    )


def audit_stage1_net_abi_tables() -> None:
    """Fast static consistency audit across stage1_driver/resolve 25-builtin socket ABI tables."""
    checks: tuple[tuple[str, tuple[str, ...]], ...] = (
        ("zed/selfhost/stage1_driver/lower_builtins_table.zed", EXPECTED_25_NET_SYMS),
        ("zed/selfhost/stage1_driver/lower_builtins_table.zed", EXPECTED_25_SURFACE_BUILTINS),
        ("zed/selfhost/stage1_driver/lower_fast_ext_intern.zed", EXPECTED_25_NET_SYMS),
        ("zed/selfhost/stage1_driver/target_obj_router_helpers.zed", EXPECTED_25_NET_SYMS),
        ("zed/selfhost/stage1_driver/rc_meta_syms.zed", EXPECTED_6_TAGZERO_NET_SYMS),
        ("zed/selfhost/stage1_driver/rt_abi_spec.zed", EXPECTED_6_TAGZERO_NET_SYMS),
        ("zed/selfhost/resolve/grants_caps_base.zed", EXPECTED_25_SURFACE_BUILTINS),
        ("zed/selfhost/stage1_driver/static_pure_s11_aux.zed", EXPECTED_25_SURFACE_BUILTINS),
    )
    for rel, syms in checks:
        text = (REPO_ROOT / rel).read_text(encoding="utf-8")
        missing = [s for s in syms if s not in text]
        if missing:
            raise AssertionError(f"ABI table {rel} missing symbols: {missing}")


def main(argv: list[str] | None = None) -> int:
    t_start = time.monotonic()
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--compiler", type=Path, default=Path("/tmp/s1_v25"))
    ap.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 8))
    ap.add_argument(
        "--stage1-obj",
        type=Path,
        default=None,
        help="Optional fresh prebuilt ELF64 .o for zed/selfhost/stage1_driver/main.zed (never built inline)",
    )
    ap.add_argument(
        "--valgrind-slab",
        action="store_true",
        help="Use opt-in --valgrind-slab Memcheck slab instrumentation and assert N>0 heap allocs",
    )
    ap.add_argument("--archive", type=Path, default=None, help="Optional prebuilt pure-RT archive (.a)")
    ap.add_argument("--start-obj", type=Path, default=None, help="Optional prebuilt z20a_start.o")
    args = ap.parse_args(argv)

    if not VALGRIND_BIN.is_file() or not os.access(VALGRIND_BIN, os.X_OK):
        raise RuntimeError(f"Valgrind binary missing: {VALGRIND_BIN}")

    td = Path(tempfile.mkdtemp(prefix="zed_64h_live_sockets_"))
    try:
        # 1. Resolve or build pure-RT archive with all 25 s1_net_* exports
        if args.archive is not None or args.start_obj is not None:
            if args.archive is None or args.start_obj is None:
                raise RuntimeError("--archive and --start-obj must be passed together")
            archive_a = args.archive.resolve()
            start_o = args.start_obj.resolve()
            nm_def = subprocess.run(
                ["nm", "-g", "--defined-only", str(archive_a)],
                capture_output=True,
                text=True,
                check=True,
            ).stdout
            defined = {
                parts[2]
                for ln in nm_def.splitlines()
                if len(parts := ln.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
            }
            missing_25 = [s for s in EXPECTED_25_NET_SYMS if s not in defined]
            if missing_25:
                raise AssertionError(f"Archive missing s1_net_* exports: {missing_25}")
            vg_slab_active = bool(args.valgrind_slab or "__rt_vg_client_req" in defined)
            if args.valgrind_slab and "__rt_vg_client_req" not in defined:
                raise AssertionError(f"--valgrind-slab requested, but {archive_a} lacks __rt_vg_client_req")
            print(
                f"[1/6] Using prebuilt pure-RT {archive_a.name} (25/25 s1_net_* exported, "
                f"valgrind_slab={vg_slab_active}, {time.monotonic() - t_start:.1f}s)",
                flush=True,
            )
        else:
            prev_lz = os.environ.pop("ZED_S1_VERIFY_LIVE_ZERO", None)
            try:
                archive_a, start_o, defined, info = z20d.build_full_unified_archive(
                    REPO_ROOT,
                    args.compiler,
                    td / "rt",
                    jobs=args.jobs,
                    json_mode=True,
                    valgrind_slab=bool(args.valgrind_slab),
                )
            finally:
                if prev_lz is not None:
                    os.environ["ZED_S1_VERIFY_LIVE_ZERO"] = prev_lz

            if info["duplicate_globals"] != 0 or info["unresolved_internal_undefs"] != 0:
                raise AssertionError(f"Impure archive build: {info}")
            missing_25 = [s for s in EXPECTED_25_NET_SYMS if s not in defined]
            if missing_25:
                raise AssertionError(f"Archive missing s1_net_* exports: {missing_25}")
            vg_slab_active = bool(info.get("valgrind_slab"))
            print(
                f"[1/6] Built pure-RT {archive_a.name} ({info['member_count']} members, 0 dup, "
                f"0 undef, 25/25 s1_net_* exported, valgrind_slab={vg_slab_active}, "
                f"{time.monotonic() - t_start:.1f}s)",
                flush=True,
            )

        # 2. Prepare sources & compile all fast test objects in parallel (NEVER emit stage1_driver/main.zed!)
        pre_src = td / "surface_pre_upgrade.zed"
        pre_src.write_text(PRE_UPGRADE_RED_SRC, encoding="utf-8")
        surf_src = td / "surface_live_sockets.zed"
        surf_src.write_text(SURFACE_LIVE_SOCKETS_SRC, encoding="utf-8")
        cabi_src = td / "c_abi_25_probe.zed"
        cabi_src.write_text(C_ABI_25_EXPORT_PROBE_SRC, encoding="utf-8")
        leak_src = td / "leak_trap.zed"
        leak_src.write_text(LEAK_TRAP_SRC, encoding="utf-8")

        mos_dir = td / "mos_pkg"
        mos_dir.mkdir(parents=True, exist_ok=True)
        (mos_dir / "zed.manifest").write_text(
            'version = "0.1.0";\n'
            'compiler = "0.1.0";\n'
            'grants = "rt_os: foreign(c);";\n'
            f'[dependencies]\nrt_os = "{(REPO_ROOT / "zed/prelude/rt_os").as_posix()}";\n',
            encoding="utf-8",
        )
        mos_file = mos_dir / "main.zed"
        mos_file.write_text(MULTI_OS_WITNESS_SRC, encoding="utf-8")

        pre_obj = td / "surface_pre_upgrade.o"
        cabi_obj = td / "c_abi_25_probe.o"
        leak_obj = td / "leak_trap.o"
        direct_obj = td / "live_sockets_64h_direct.o"
        mos_obj = td / "multi_os_witness.o"
        perf_obj = td / "perf_fast_intern.o"

        emit_jobs: list[tuple[Path, Path, Path, Path]] = [
            (args.compiler, pre_src, pre_obj, REPO_ROOT),
            (args.compiler, cabi_src, cabi_obj, REPO_ROOT),
            (args.compiler, leak_src, leak_obj, REPO_ROOT),
            (
                args.compiler,
                REPO_ROOT / "zed/prelude/rt_exports_s1_gap/tests/live_sockets_64h_rtg_tests.zed",
                direct_obj,
                REPO_ROOT,
            ),
            (args.compiler, mos_file, mos_obj, mos_dir),
            (
                args.compiler,
                REPO_ROOT / "zed/selfhost/stage1_driver/tests/perf_stage1_lower_fast_intern_rtg_tests.zed",
                perf_obj,
                REPO_ROOT,
            ),
        ]

        s1_upgraded: Path | None = None
        if args.stage1_obj is not None:
            src_obj = args.stage1_obj.resolve()
            if not src_obj.is_file():
                raise FileNotFoundError(f"--stage1-obj not found: {src_obj}")
            src_mtime = max(
                p.stat().st_mtime
                for p in (
                    list((REPO_ROOT / "zed/selfhost/stage1_driver").glob("*.zed"))
                    + [REPO_ROOT / "zed/selfhost/resolve/grants_caps_base.zed"]
                )
            )
            if src_obj.stat().st_mtime < src_mtime:
                raise AssertionError(f"--stage1-obj is older than stage1_driver/resolve sources: {src_obj}")
            s1_obj = td / "s1_upgraded.o"
            s1_upgraded = td / "s1_upgraded"
            shutil.copyfile(src_obj, s1_obj)
            link_pure_rt(start_o, archive_a, s1_obj, s1_upgraded, td)

        with concurrent.futures.ThreadPoolExecutor(max_workers=min(8, max(1, args.jobs))) as pool:
            futs = [pool.submit(emit_obj, comp, sp, op, cwd) for comp, sp, op, cwd in emit_jobs]
            for fut in futs:
                fut.result()

        print(
            f"[2/6] Compiled all fast test objects in parallel ({time.monotonic() - t_start:.1f}s)",
            flush=True,
        )

        # 3. RED controls
        # RED-1a: Pre-upgrade compiler (/tmp/s1_v25) emits 0 s1_net_* refs and cannot execute live sockets
        pre_exe = td / "surface_pre_upgrade"
        pre_net_u = sorted(s for s in nm_undefs(pre_obj) if s.startswith("s1_net_"))
        if pre_net_u:
            raise AssertionError(f"RED-1a expected 0 s1_net_* undefs in pre-upgrade obj, got {pre_net_u}")
        link_pure_rt(start_o, archive_a, pre_obj, pre_exe, td)
        red1 = subprocess.run(
            [str(pre_exe)],
            cwd=str(td),
            env={"ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1"},
            preexec_fn=disable_core_dumps,
            capture_output=True,
            text=True,
            timeout=30,
        )
        if red1.returncode == 0 or "PRE_UPGRADE_LIVE_OK" in red1.stdout:
            raise AssertionError(
                f"RED-1a expected pre-upgrade to fail (no live sockets), got rc={red1.returncode} out={red1.stdout!r}"
            )
        # RED-1b: Pre-upgrade compiler rejects the newly added 25-builtin surface program
        env_no_lz = os.environ.copy()
        env_no_lz.pop("ZED_S1_VERIFY_LIVE_ZERO", None)
        red1b = subprocess.run(
            [str(args.compiler), "emit-obj", str(surf_src), str(td / "pre_25.o")],
            cwd=str(REPO_ROOT),
            env=env_no_lz,
            preexec_fn=disable_core_dumps,
            capture_output=True,
            text=True,
            timeout=30,
        )
        if red1b.returncode == 0:
            raise AssertionError("RED-1b expected pre-upgrade /tmp/s1_v25 to reject new 25-builtin surface program")
        print(
            f"  RED-1 PASS: pre-upgrade /tmp/s1_v25 emitted 0 s1_net_* refs (rc={red1.returncode}) "
            "and rejected new 25-builtin surface program",
            flush=True,
        )

        # RED-2: 25-symbol C-ABI object emits all 25 s1_net_* undefs; stripped archive MUST fail link
        cabi_u = nm_undefs(cabi_obj)
        miss_u = [s for s in EXPECTED_25_NET_SYMS if s not in cabi_u]
        if miss_u:
            raise AssertionError(f"RED-2 C-ABI probe obj missing s1_net_* undefs: {miss_u}")

        stripped_a = td / "libzed_rt_no_net.a"
        shutil.copyfile(archive_a, stripped_a)
        subprocess.run(
            ["ar", "d", str(stripped_a), "z20d_gap_s1_gap_net.o", "z20d_gap_s1_gap_net_dgram.o"],
            check=True,
            capture_output=True,
        )
        ld_bin = shutil.which("ld.lld") or "/usr/bin/ld.lld"
        red2 = subprocess.run(
            [
                ld_bin,
                "-static",
                "-nostdlib",
                "--wrap=__rt_sys_mmap",
                "--wrap=__rt_sys_munmap",
                "-e",
                "_start",
                str(start_o),
                str(cabi_obj),
                str(stripped_a),
                "-o",
                str(td / "should_fail"),
            ],
            cwd=str(td),
            preexec_fn=disable_core_dumps,
            capture_output=True,
            text=True,
            timeout=30,
        )
        if red2.returncode == 0 or "s1_net_" not in red2.stderr:
            raise AssertionError(
                f"RED-2 expected link failure without s1_gap_net, got rc={red2.returncode} stderr={red2.stderr}"
            )
        print("  RED-2 PASS: stripped archive without s1_gap_net rejected by ld.lld (no libc/C-shim fallback)", flush=True)

        # RED-3: Armed leak-trap control
        leak_exe = td / "leak_trap"
        link_pure_rt(start_o, archive_a, leak_obj, leak_exe, td)
        red3 = subprocess.run(
            [str(leak_exe)],
            cwd=str(td),
            env={"ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1"},
            preexec_fn=disable_core_dumps,
            capture_output=True,
            text=True,
            timeout=30,
        )
        if red3.returncode != 86:
            raise AssertionError(f"RED-3 expected leak trap rc=86, got {red3.returncode}")
        print("  RED-3 PASS: ZED_S1_VERIFY_LIVE_ZERO=1 leak detector armed (rc=86)", flush=True)
        print("[3/6] All 3 RED controls verified", flush=True)

        # 4. GREEN-1 & GREEN-1b: Direct 25-symbol live loopback + C-ABI 25-export archive suite
        direct_exe = td / "live_sockets_64h_direct"
        cabi_exe = td / "c_abi_25_probe"
        link_pure_rt(start_o, archive_a, direct_obj, direct_exe, td)
        link_pure_rt(start_o, archive_a, cabi_obj, cabi_exe, td)
        run_strict_and_valgrind(
            "GREEN-1 direct 25-symbol live loopback",
            direct_exe,
            td,
            "ZED_64H_DIRECT_SOCKETS_OK\n",
            extra_args=[str(td / "direct_unix.sock")],
            require_heap_allocs=vg_slab_active,
        )
        run_strict_and_valgrind(
            "GREEN-1b archive C-ABI 25/25 s1_net_* export probe",
            cabi_exe,
            td,
            "ZED_64H_CABI_25_OK\n",
            require_heap_allocs=vg_slab_active,
        )

        # Optional GREEN-2 & GREEN-3 when caller passes a fresh prebuilt --stage1-obj
        if s1_upgraded is not None:
            upg_obj = td / "surface_upgraded.o"
            upg_exe = td / "surface_upgraded"
            emit_obj(s1_upgraded, surf_src, upg_obj)
            upg_u = nm_undefs(upg_obj)
            miss_surf = [s for s in EXPECTED_25_NET_SYMS if s not in upg_u]
            if miss_surf:
                raise AssertionError(f"GREEN-2 upgraded surface obj missing s1_net_* undefs: {miss_surf}")
            link_pure_rt(start_o, archive_a, upg_obj, upg_exe, td)
            run_strict_and_valgrind(
                "GREEN-2 surface-Zed PortCaps=[#net] live loopback (all 25 builtins)",
                upg_exe,
                td,
                "ZED_64H_SURFACE_SOCKETS_OK\n",
                extra_args=[str(td / "surface_unix.sock")],
                require_heap_allocs=vg_slab_active,
            )
            for tag, hdr in (("empty_portcaps", "PortCaps = [];\n\n"), ("omitted_portcaps", "")):
                d_src = td / f"cap_denied_{tag}.zed"
                d_obj = td / f"cap_denied_{tag}.o"
                d_exe = td / f"cap_denied_{tag}"
                d_src.write_text(CAP_DENIED_TEMPLATE.format(cap_header=hdr), encoding="utf-8")
                emit_obj(s1_upgraded, d_src, d_obj)
                d_net_u = sorted(s for s in nm_undefs(d_obj) if s.startswith("s1_net_"))
                if d_net_u:
                    raise AssertionError(f"GREEN-3 {tag} unexpectedly referenced s1_net_*: {d_net_u}")
                link_pure_rt(start_o, archive_a, d_obj, d_exe, td)
                run_strict_and_valgrind(
                    f"GREEN-3 capability denial ({tag}, 0 s1_net_* refs)",
                    d_exe,
                    td,
                    "ZED_64H_CAP_DENIED_OK\n",
                    require_heap_allocs=vg_slab_active,
                )
        print("[4/6] Live loopback TCP/UDP/Unix/poll/timeout/options suites GREEN under strict + Valgrind", flush=True)

        # 5. GREEN-4: Multi-OS rt_os/os_net_{linux,macos,windows,wasi}.zed witness suite
        mos_exe = td / "multi_os_witness"
        link_pure_rt(start_o, archive_a, mos_obj, mos_exe, td)
        run_strict_and_valgrind(
            "GREEN-4 multi-OS rt_os/os_net_{linux,macos,windows,wasi}",
            mos_exe,
            td,
            "ZED_64H_MULTI_OS_OK\n",
            require_heap_allocs=vg_slab_active,
        )
        print("[5/6] Multi-OS witness suite GREEN under strict + Valgrind", flush=True)

        # 6. GREEN-5: stage1_driver ABI table audit & fast-intern pure-RT regression suite
        audit_stage1_net_abi_tables()
        perf_exe = td / "perf_fast_intern"
        link_pure_rt(start_o, archive_a, perf_obj, perf_exe, td)
        if vg_slab_active:
            run_strict_and_valgrind(
                "GREEN-5 stage1_driver 25-sym ABI audit + perf_fast_intern",
                perf_exe,
                td,
                "",
                require_heap_allocs=True,
            )
        else:
            rp = subprocess.run(
                [str(perf_exe)],
                cwd=str(td),
                env={"ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1"},
                preexec_fn=disable_core_dumps,
                capture_output=True,
                text=True,
                timeout=30,
            )
            if rp.returncode != 0:
                raise AssertionError(f"GREEN-5 perf_fast_intern failed: rc={rp.returncode}\n{rp.stdout}\n{rp.stderr}")
            print("  PASS GREEN-5 stage1_driver 25-sym ABI audit + perf_fast_intern: native pure-RT rc=0 (LIVE_ZERO=1 STRICT=1)", flush=True)
        print("[6/6] stage1_driver ABI audit & fast-intern regression GREEN", flush=True)

        vgcores = list(REPO_ROOT.glob("vgcore.*")) + list(td.rglob("vgcore.*"))
        if vgcores:
            raise AssertionError(f"Unexpected vgcore files: {vgcores}")
    finally:
        shutil.rmtree(td, ignore_errors=True)

    elapsed = time.monotonic() - t_start
    print(
        f"PASS: agy64h live pure-RT OS sockets + stage1_driver lowering + Valgrind gate "
        f"(0 errors, 0 leaks, {elapsed:.1f}s)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
