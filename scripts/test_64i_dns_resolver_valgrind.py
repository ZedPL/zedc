#!/usr/bin/env python3
"""Pure-Zed RFC-1035 DNS / Host Lookup Resolver Native Strict & Valgrind Gate (`agy64i`).

End-to-end verification of:
- `zed/prelude/rt_os/{os_net_dns_wire,os_net_dns_sys,os_net_dns,os_net_dns_rtg_tests}.zed`
- `zed/prelude/rt_exports_s1_gap/{s1_gap_net_dns_wire,s1_gap_net_dns_sys,s1_gap_net_dns}.zed`

Builds `libzed_rt_pure_full.a` + CRT-free `z20a_start.o` via:
  `scripts/pure_zed_rt_link_helper.py build-rt --compiler /tmp/s1_v25 --out-dir <td/> --jobs 8`
and verifies:
1. All 7 DNS `.zed` files pass `/tmp/stage2_latest fmt --check`, `<= 500L` (split files `<= 490L`),
   `<= 110C`, `<= 80L`/fn, `PortCaps = []`, `/tmp/stage2_latest check`, and `/tmp/s1_v25 check`.
2. `libzed_rt_pure_full.a` exports all 5 `@export_c("s1_net_*")` DNS symbols with 0 duplicates and
   0 libc `getaddrinfo`/`getnameinfo`/`gethostbyname` references.
3. Standalone `zed/prelude/rt_os/os_net_dns_rtg_tests.zed` passes native strict
   (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`) AND Valgrind (`--error-exitcode=99`, 0 errors / 0 leaks).
4. Live loopback UDP + TCP mock-DNS E2E suites for BOTH `os_net_dns` (pure-Zed API) AND `s1_gap_net_dns`
   (`@export_c` C-ABI via `ZED_DNS_HOSTS_FILE` / `ZED_DNS_RESOLV_CONF` / `ZED_DNS_PORT` / `ZED_DNS_TIMEOUT_MS`)
   covering IPv4/IPv6 literal fast-path, `/etc/hosts`, `localhost`, `/etc/resolv.conf` (`search` + `ndots`),
   `A`, `AAAA`, dual-stack, inline & multi-hop `CNAME`, IPv4/IPv6 `PTR`, `NXDOMAIN`, `TC=1` TCP fallback,
   and compression-pointer loop rejection — ALL passing native strict AND Valgrind (`cwd=td`, 0 errors /
   0 leaks / 0 `vgcore.*`), plus armed leak negative control (`rc=86`).
"""

from __future__ import annotations

import argparse
import os
import re
import resource
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
VALGRIND_BIN = Path("/usr/bin/valgrind")
STAGE2_BIN = Path("/tmp/stage2_latest")

DNS_FILES: tuple[tuple[str, int], ...] = (
    ("zed/prelude/rt_os/os_net_dns_wire.zed", 500),
    ("zed/prelude/rt_os/os_net_dns_sys.zed", 500),
    ("zed/prelude/rt_os/os_net_dns.zed", 500),
    ("zed/prelude/rt_os/os_net_dns_rtg_tests.zed", 490),
    ("zed/prelude/rt_exports_s1_gap/s1_gap_net_dns_wire.zed", 490),
    ("zed/prelude/rt_exports_s1_gap/s1_gap_net_dns_sys.zed", 490),
    ("zed/prelude/rt_exports_s1_gap/s1_gap_net_dns.zed", 490),
)

REQUIRED_EXPORT_C_SYMS: tuple[str, ...] = (
    "s1_net_resolve_host",
    "s1_net_resolve_host_all",
    "s1_net_resolve_reverse",
    "s1_net_resolve_reverse_word",
    "s1_net_parse_host_port",
)

FORBIDDEN_LIBC_NET_SYMS: frozenset[str] = frozenset(
    {"getaddrinfo", "freeaddrinfo", "getnameinfo", "gethostbyname", "gethostbyaddr"}
)


def disable_core_dumps() -> None:
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def env_without_live_zero() -> dict[str, str]:
    env = os.environ.copy()
    env.pop("ZED_S1_VERIFY_LIVE_ZERO", None)
    return env


def run_checked(
    cmd: list[str], *, cwd: Path, env: dict[str, str] | None = None, timeout: float = 180.0
) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def audit_dns_sources(compiler: Path) -> None:
    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    cenv = env_without_live_zero()
    for rel, max_lines in DNS_FILES:
        path = REPO_ROOT / rel
        if not path.is_file():
            raise AssertionError(f"Missing DNS source file: {path}")
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        if len(lines) > max_lines:
            raise AssertionError(f"{rel}: {len(lines)}L exceeds {max_lines}L")
        max_col = max((len(l) for l in lines), default=0)
        if max_col > 110:
            raise AssertionError(f"{rel}: max column {max_col}C exceeds 110C")
        if "PortCaps = [];" not in text:
            raise AssertionError(f"{rel}: missing `PortCaps = [];`")
        starts = [i for i, l in enumerate(lines) if fn_re.match(l)]
        max_fn = 0
        for idx, s in enumerate(starts):
            e = starts[idx + 1] if idx + 1 < len(starts) else len(lines)
            while e > s and (
                lines[e - 1].strip() == ""
                or lines[e - 1].startswith("//")
                or lines[e - 1].startswith("@")
            ):
                e -= 1
            max_fn = max(max_fn, e - s)
        if max_fn > 80:
            raise AssertionError(f"{rel}: max function {max_fn}L exceeds 80L")
        run_checked([str(STAGE2_BIN), "fmt", "--check", str(path)], cwd=REPO_ROOT, env=cenv)
        run_checked([str(STAGE2_BIN), "check", str(path)], cwd=REPO_ROOT, env=cenv)
        run_checked([str(compiler), "check", str(path)], cwd=REPO_ROOT, env=cenv)
    print(
        f"[1/5] Source gates PASS ({len(DNS_FILES)} DNS .zed files: fmt --check, <=500L/<=490L, "
        f"<=110C, <=80L/fn, stage2_latest check, {compiler.name} check)",
        flush=True,
    )


def build_pure_rt(compiler: Path, out_dir: Path, jobs: int) -> tuple[Path, Path]:
    helper = REPO_ROOT / "scripts/pure_zed_rt_link_helper.py"
    proc = run_checked(
        [
            sys.executable,
            str(helper),
            "build-rt",
            "--compiler",
            str(compiler),
            "--out-dir",
            str(out_dir),
            "--jobs",
            str(jobs),
        ],
        cwd=REPO_ROOT,
        env=env_without_live_zero(),
        timeout=300.0,
    )
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) < 2:
        raise RuntimeError(f"Unexpected build-rt output:\n{proc.stdout}\n{proc.stderr}")
    arc = Path(lines[-2])
    st = Path(lines[-1])
    if not arc.is_file() or not st.is_file():
        raise RuntimeError(f"Missing built RT files: {arc}, {st}")

    nm_def = run_checked(["nm", "-g", "--defined-only", str(arc)], cwd=REPO_ROOT).stdout
    defs: set[str] = set()
    for ln in nm_def.splitlines():
        parts = ln.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}:
            defs.add(parts[2])
    missing = [s for s in REQUIRED_EXPORT_C_SYMS if s not in defs]
    if missing:
        raise AssertionError(f"{arc.name} missing DNS @export_c symbols: {missing}")

    nm_all = run_checked(["nm", str(arc)], cwd=REPO_ROOT).stdout
    all_syms = {parts[-1] for ln in nm_all.splitlines() if (parts := ln.split())}
    bad_libc = sorted(FORBIDDEN_LIBC_NET_SYMS & all_syms)
    if bad_libc:
        raise AssertionError(f"{arc.name} references forbidden libc DNS symbols: {bad_libc}")
    print(
        f"[2/5] Built {arc.name} + {st.name} via pure_zed_rt_link_helper.py "
        f"(5/5 s1_net_* exported, 0 libc DNS refs)",
        flush=True,
    )
    return arc, st


def encode_dns_name(name: str) -> bytes:
    name = name.rstrip(".")
    if not name:
        return b"\x00"
    out = bytearray()
    for lab in name.split("."):
        b = lab.encode("ascii")
        out.append(len(b))
        out.extend(b)
    out.append(0)
    return bytes(out)


def decode_dns_qname(pkt: bytes, off: int) -> tuple[str, int]:
    labs: list[str] = []
    pos = off
    while pos < len(pkt):
        ln = pkt[pos]
        if ln == 0:
            return ".".join(labs).lower(), pos + 1
        if (ln & 0xC0) == 0xC0:
            ptr = ((ln & 0x3F) << 8) | pkt[pos + 1]
            tail, _ = decode_dns_qname(pkt, ptr)
            if tail:
                labs.append(tail)
            return ".".join(labs).lower(), pos + 2
        labs.append(pkt[pos + 1 : pos + 1 + ln].decode("ascii", errors="replace"))
        pos += 1 + ln
    return ".".join(labs).lower(), pos


def pack_rr(owner: bytes, rtype: int, rdata: bytes, ttl: int = 60) -> bytes:
    return owner + struct.pack("!HHIH", rtype, 1, ttl, len(rdata)) + rdata


class LoopbackMockDnsServer:
    """Real loopback 127.0.0.1 UDP + TCP RFC-1035 mock DNS server on a shared ephemeral port."""

    def __init__(self) -> None:
        self.udp_sock: socket.socket | None = None
        self.tcp_sock: socket.socket | None = None
        self.port = 0
        for _ in range(64):
            us = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            us.bind(("127.0.0.1", 0))
            port = us.getsockname()[1]
            ts = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            ts.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            try:
                ts.bind(("127.0.0.1", port))
                ts.listen(16)
                us.settimeout(0.1)
                ts.settimeout(0.1)
                self.udp_sock = us
                self.tcp_sock = ts
                self.port = port
                break
            except OSError:
                us.close()
                ts.close()
        if self.port == 0 or self.udp_sock is None or self.tcp_sock is None:
            raise RuntimeError("Failed to bind shared loopback UDP+TCP port")

        self._stop = threading.Event()
        self._lock = threading.Lock()
        self.udp_count = 0
        self.tcp_count = 0
        self.seen: list[tuple[str, str, int]] = []
        self._threads = [
            threading.Thread(target=self._udp_loop, daemon=True),
            threading.Thread(target=self._tcp_loop, daemon=True),
        ]

    def start(self) -> None:
        for t in self._threads:
            t.start()

    def stop(self) -> None:
        self._stop.set()
        for t in self._threads:
            t.join(timeout=2.0)
        if self.udp_sock:
            self.udp_sock.close()
        if self.tcp_sock:
            self.tcp_sock.close()

    def build_reply(self, req: bytes, *, via_tcp: bool) -> bytes:
        if len(req) < 12:
            return b""
        txid, _rflags, _qd = struct.unpack("!HHH", req[:6])
        qname, qend = decode_dns_qname(req, 12)
        if qend + 4 > len(req):
            return b""
        qtype, qclass = struct.unpack("!HH", req[qend : qend + 4])
        qsec = req[12 : qend + 4]
        ptr_q = b"\xc0\x0c"

        with self._lock:
            if via_tcp:
                self.tcp_count += 1
            else:
                self.udp_count += 1
            self.seen.append(("tcp" if via_tcp else "udp", qname, qtype))

        def hdr(rcode: int, ancount: int, *, tc: bool = False) -> bytes:
            fl = 0x8180 | (0x0200 if tc else 0) | (rcode & 0xF)
            return struct.pack("!HHHHHH", txid, fl, 1, ancount, 0, 0)

        if qname == "missing.zed.test" or qname == "250.113.0.203.in-addr.arpa":
            return hdr(3, 0) + qsec

        if qname == "loop-self.zed.test":
            # Answer owner name is a compression pointer to itself (offset = 12 + len(qsec)).
            ans_off = 12 + len(qsec)
            self_ptr = struct.pack("!H", 0xC000 | ans_off)
            return hdr(0, 1) + qsec + pack_rr(self_ptr, 1, socket.inet_aton("198.51.100.1"))

        if qname == "loop-cname.zed.test":
            # Answer CNAME RDATA contains a 2-node compression cycle: rdata_off <-> rdata_off + 2.
            rdata_off = 12 + len(qsec) + 12
            cyc = struct.pack("!HH", 0xC000 | (rdata_off + 2), 0xC000 | rdata_off)
            return hdr(0, 1) + qsec + pack_rr(ptr_q, 5, cyc)

        if qname == "tc-big.zed.test":
            if qtype == 1 and not via_tcp:
                # RFC-1035 truncated UDP reply (TC=1) with partial answer cut off mid-RR.
                partial = ptr_q + struct.pack("!HHIH", 1, 1, 60, 4) + b"\xc6\x33"
                return hdr(0, 1, tc=True) + qsec + partial
            if qtype == 1 and via_tcp:
                rrs = b"".join(
                    pack_rr(ptr_q, 1, socket.inet_aton(f"198.51.100.{201 + i}"))
                    for i in range(4)
                )
                return hdr(0, 4) + qsec + rrs
            return hdr(0, 0) + qsec

        if qname == "a-only.zed.test":
            if qtype == 1:
                rrs = pack_rr(ptr_q, 1, socket.inet_aton("203.0.113.10")) + pack_rr(
                    ptr_q, 1, socket.inet_aton("203.0.113.11")
                )
                return hdr(0, 2) + qsec + rrs
            return hdr(0, 0) + qsec

        if qname == "aaaa-only.zed.test":
            if qtype == 28:
                rr = pack_rr(ptr_q, 28, socket.inet_pton(socket.AF_INET6, "2001:db8::cafe"))
                return hdr(0, 1) + qsec + rr
            return hdr(0, 0) + qsec

        if qname == "dual.zed.test":
            if qtype == 1:
                return hdr(0, 1) + qsec + pack_rr(ptr_q, 1, socket.inet_aton("198.51.100.7"))
            if qtype == 28:
                return hdr(0, 1) + qsec + pack_rr(
                    ptr_q, 28, socket.inet_pton(socket.AF_INET6, "2001:db8:1::7")
                )
            return hdr(0, 0) + qsec

        if qname == "cname-inline.zed.test":
            # In-packet CNAME -> target-inline.zed.test + A/AAAA for target-inline.zed.test.
            tgt_wire = encode_dns_name("target-inline.zed.test")
            rr_c = pack_rr(ptr_q, 5, tgt_wire)
            tgt_ptr = struct.pack("!H", 0xC000 | (12 + len(qsec) + 12))
            if qtype == 1:
                rr_ip = pack_rr(tgt_ptr, 1, socket.inet_aton("198.51.100.42"))
                return hdr(0, 2) + qsec + rr_c + rr_ip
            if qtype == 28:
                rr_ip = pack_rr(tgt_ptr, 28, socket.inet_pton(socket.AF_INET6, "2001:db8::42"))
                return hdr(0, 2) + qsec + rr_c + rr_ip
            return hdr(0, 0) + qsec

        if qname == "cname-chase.zed.test":
            # Multi-query CNAME chase: returns ONLY CNAME -> hop2.zed.test.
            return hdr(0, 1) + qsec + pack_rr(ptr_q, 5, encode_dns_name("hop2.zed.test"))

        if qname == "hop2.zed.test":
            if qtype == 1:
                return hdr(0, 1) + qsec + pack_rr(ptr_q, 1, socket.inet_aton("198.51.100.99"))
            return hdr(0, 0) + qsec

        if qname == "svc.search.zed.test":
            if qtype == 1:
                return hdr(0, 1) + qsec + pack_rr(ptr_q, 1, socket.inet_aton("198.51.100.55"))
            return hdr(0, 0) + qsec

        if qname == "10.113.0.203.in-addr.arpa" and qtype == 12:
            return hdr(0, 1) + qsec + pack_rr(ptr_q, 12, encode_dns_name("a-only.zed.test"))

        v6_ptr = "e.f.a.c.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.8.b.d.0.1.0.0.2.ip6.arpa"
        if qname == v6_ptr and qtype == 12:
            return hdr(0, 1) + qsec + pack_rr(ptr_q, 12, encode_dns_name("aaaa-only.zed.test"))

        return hdr(3, 0) + qsec

    def _udp_loop(self) -> None:
        assert self.udp_sock is not None
        while not self._stop.is_set():
            try:
                data, addr = self.udp_sock.recvfrom(4096)
            except socket.timeout:
                continue
            except OSError:
                break
            rep = self.build_reply(data, via_tcp=False)
            if rep:
                self.udp_sock.sendto(rep, addr)

    def _tcp_loop(self) -> None:
        assert self.tcp_sock is not None
        while not self._stop.is_set():
            try:
                conn, _addr = self.tcp_sock.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            with conn:
                conn.settimeout(2.0)
                try:
                    hdr2 = self._recv_exact(conn, 2)
                    if not hdr2:
                        continue
                    mlen = struct.unpack("!H", hdr2)[0]
                    req = self._recv_exact(conn, mlen)
                    if not req:
                        continue
                    rep = self.build_reply(req, via_tcp=True)
                    if rep:
                        conn.sendall(struct.pack("!H", len(rep)) + rep)
                except OSError:
                    continue

    @staticmethod
    def _recv_exact(conn: socket.socket, n: int) -> bytes:
        buf = bytearray()
        while len(buf) < n:
            chunk = conn.recv(n - len(buf))
            if not chunk:
                return b""
            buf.extend(chunk)
        return bytes(buf)


def build_os_live_e2e_src(hosts_path: Path, resolv_path: Path, port: int) -> str:
    return f"""PortCaps = [];

import rt_os.os_net_dns.{{dns_resolve_reverse_with_config, dns_resolve_with_config}};
import rt_os.os_net_dns_sys.{{dns_sys_read_etc_file}};

local sget(xs: [Utf8String], i: int) -> Utf8String = xs[i] else #outOfBounds -> @sentinel "";

main() -> int {{
    hosts = dns_sys_read_etc_file("{hosts_path.as_posix()}");
    resolv = dns_sys_read_etc_file("{resolv_path.as_posix()}");
    pt = {port};

    // 1. Literal IPv4/IPv6 fast-path, /etc/hosts, localhost
    ok_lit = match dns_resolve_with_config("192.0.2.77", hosts, resolv, pt, 2000) {{
        #ok(xs) -> xs.len == 1 && sget(xs, 0) == "192.0.2.77",
        _ -> false,
    }}
        && match dns_resolve_with_config("2001:0DB8::0077", hosts, resolv, pt, 2000) {{
            #ok(xs) -> xs.len == 1 && sget(xs, 0) == "2001:db8::77",
            _ -> false,
        }}
        && match dns_resolve_with_config("hosts-box.local", hosts, resolv, pt, 2000) {{
            #ok(xs) -> xs.len == 2 && sget(xs, 0) == "10.99.0.1" && sget(xs, 1) == "fd99::1",
            _ -> false,
        }}
        && match dns_resolve_reverse_with_config("FD99:0000::1", hosts, resolv, pt, 2000) {{
            #ok(nm) -> nm == "hosts-box.local",
            _ -> false,
        }}
        && match dns_resolve_with_config("localhost", "", resolv, pt, 2000) {{
            #ok(xs) -> xs.len == 2 && sget(xs, 0) == "127.0.0.1" && sget(xs, 1) == "::1",
            _ -> false,
        }};

    // 2. Live UDP A, AAAA, dual-stack, inline CNAME, multi-hop CNAME chase, search-domain
    ok_udp = match dns_resolve_with_config("a-only.zed.test", hosts, resolv, pt, 2000) {{
        #ok(xs) -> xs.len == 2 && sget(xs, 0) == "203.0.113.10" && sget(xs, 1) == "203.0.113.11",
        _ -> false,
    }}
        && match dns_resolve_with_config("aaaa-only.zed.test", hosts, resolv, pt, 2000) {{
            #ok(xs) -> xs.len == 1 && sget(xs, 0) == "2001:db8::cafe",
            _ -> false,
        }}
        && match dns_resolve_with_config("dual.zed.test", hosts, resolv, pt, 2000) {{
            #ok(xs) -> xs.len == 2 && sget(xs, 0) == "198.51.100.7" && sget(xs, 1) == "2001:db8:1::7",
            _ -> false,
        }}
        && match dns_resolve_with_config("cname-inline.zed.test", hosts, resolv, pt, 2000) {{
            #ok(xs) -> xs.len == 2 && sget(xs, 0) == "198.51.100.42" && sget(xs, 1) == "2001:db8::42",
            _ -> false,
        }}
        && match dns_resolve_with_config("cname-chase.zed.test", hosts, resolv, pt, 2000) {{
            #ok(xs) -> xs.len == 1 && sget(xs, 0) == "198.51.100.99",
            _ -> false,
        }}
        && match dns_resolve_with_config("svc", hosts, resolv, pt, 2000) {{
            #ok(xs) -> xs.len == 1 && sget(xs, 0) == "198.51.100.55",
            _ -> false,
        }};

    // 3. Live PTR (IPv4 + IPv6), NXDOMAIN, TC=1 TCP fallback, compression-loop rejection
    ok_adv = match dns_resolve_reverse_with_config("203.0.113.10", hosts, resolv, pt, 2000) {{
        #ok(nm) -> nm == "a-only.zed.test",
        _ -> false,
    }}
        && match dns_resolve_reverse_with_config("2001:db8::cafe", hosts, resolv, pt, 2000) {{
            #ok(nm) -> nm == "aaaa-only.zed.test",
            _ -> false,
        }}
        && dns_resolve_with_config("missing.zed.test", hosts, resolv, pt, 2000) is #err(#notFound)
        && dns_resolve_reverse_with_config("203.0.113.250", hosts, resolv, pt, 2000) is #err(#notFound)
        && match dns_resolve_with_config("tc-big.zed.test", hosts, resolv, pt, 2000) {{
            #ok(xs) -> xs.len == 4
                && sget(xs, 0) == "198.51.100.201"
                && sget(xs, 3) == "198.51.100.204",
            _ -> false,
        }}
        && dns_resolve_with_config("loop-self.zed.test", hosts, resolv, pt, 2000) is #err(#malformedPacket)
        && dns_resolve_with_config("loop-cname.zed.test", hosts, resolv, pt, 2000) is #err(#malformedPacket);

    rc = if !ok_lit {{ 11 }} else if !ok_udp {{ 12 }} else if !ok_adv {{ 13 }} else {{ 0 }};
    _w = writeStdout(if rc == 0 {{ "ZED_64I_OS_LIVE_DNS_OK\\n" }} else {{ "ZED_64I_OS_LIVE_DNS_FAIL\\n" }});
    rc
}}
"""


CABI_LIVE_E2E_SRC = """PortCaps = [];

@foreign("c", "s1_net_resolve_host")
local c_resolve_host_tag: (host: Utf8String) -> int;

@foreign("c", "s1_net_resolve_host_all")
local c_resolve_all: (host: Utf8String) -> int;

@foreign("c", "s1_net_resolve_reverse")
local c_resolve_rev: (ip: Utf8String) -> int;

@foreign("c", "s1_net_resolve_reverse_word")
local c_resolve_rev_tag: (ip: Utf8String) -> int;

@foreign("c", "s1_net_parse_host_port")
local c_parse_hp: (addr: Utf8String) -> int;

@foreign("c", "__rt_load_u64")
local c_ld64: (addr: int) -> int;

@foreign("c", "s1_str_eq")
local c_str_eq_raw: (a: int, b: Utf8String) -> int;

@foreign("c", "s1_rc_drop")
local c_rc_drop: (p: int) -> int;

local arr_elem(arr: int, i: int) -> int = c_ld64(c_ld64(arr + 16) + shl(i, 3));

local check_all1(host: Utf8String, w0: Utf8String) -> bool {
    a = c_resolve_all(host);
    ok = a != 0 && c_ld64(a) == 1 && c_str_eq_raw(arr_elem(a, 0), w0) == 1;
    _d = if a != 0 { c_rc_drop(a) } else { 0 };
    ok
}

local check_all2(host: Utf8String, w0: Utf8String, w1: Utf8String) -> bool {
    a = c_resolve_all(host);
    ok = a != 0
        && c_ld64(a) == 2
        && c_str_eq_raw(arr_elem(a, 0), w0) == 1
        && c_str_eq_raw(arr_elem(a, 1), w1) == 1;
    _d = if a != 0 { c_rc_drop(a) } else { 0 };
    ok
}

local check_all_empty(host: Utf8String) -> bool {
    a = c_resolve_all(host);
    ok = a != 0 && c_ld64(a) == 0;
    _d = if a != 0 { c_rc_drop(a) } else { 0 };
    ok
}

local check_rev(ip: Utf8String, want: Utf8String) -> bool {
    s = c_resolve_rev(ip);
    ok = s != 0 && c_str_eq_raw(s, want) == 1;
    _d = if s != 0 { c_rc_drop(s) } else { 0 };
    ok
}

local check_hp(addr: Utf8String, wh: Utf8String, wp: int) -> bool {
    bx = c_parse_hp(addr);
    ok = bx != 0 && c_str_eq_raw(c_ld64(bx), wh) == 1 && c_ld64(bx + 8) == wp;
    _d = if bx != 0 { c_rc_drop(bx) } else { 0 };
    ok
}

main() -> int {
    // 1. Literal IPv4/IPv6, /etc/hosts, localhost, host:port (all linked from libzed_rt_pure_full.a)
    ok_fast = check_all1("192.0.2.88", "192.0.2.88")
        && check_all1("2001:0DB8::0088", "2001:db8::88")
        && check_all2("hosts-box.local", "10.99.0.1", "fd99::1")
        && check_all2("localhost", "127.0.0.1", "::1")
        && check_rev("FD99:0000::1", "hosts-box.local")
        && c_resolve_host_tag("") == 1
        && check_hp("api.zed.test:443", "api.zed.test", 443)
        && check_hp("[2001:0DB8::1]:8080", "2001:db8::1", 8080)
        && check_hp("bad-no-port", "", -1);

    // 2. Live UDP A, AAAA, dual-stack, inline CNAME, multi-hop CNAME chase, search-domain
    ok_udp = check_all2("a-only.zed.test", "203.0.113.10", "203.0.113.11")
        && check_all1("aaaa-only.zed.test", "2001:db8::cafe")
        && check_all2("dual.zed.test", "198.51.100.7", "2001:db8:1::7")
        && check_all2("cname-inline.zed.test", "198.51.100.42", "2001:db8::42")
        && check_all1("cname-chase.zed.test", "198.51.100.99")
        && check_all1("svc", "198.51.100.55");

    // 3. Live PTR (IPv4 + IPv6), NXDOMAIN, TC=1 TCP fallback, compression-loop rejection
    rtc = c_resolve_all("tc-big.zed.test");
    ok_tc = rtc != 0
        && c_ld64(rtc) == 4
        && c_str_eq_raw(arr_elem(rtc, 0), "198.51.100.201") == 1
        && c_str_eq_raw(arr_elem(rtc, 3), "198.51.100.204") == 1;
    _dtc = if rtc != 0 { c_rc_drop(rtc) } else { 0 };
    ok_adv = ok_tc
        && check_rev("203.0.113.10", "a-only.zed.test")
        && check_rev("2001:db8::cafe", "aaaa-only.zed.test")
        && check_rev("203.0.113.250", "")
        && c_resolve_rev_tag("203.0.113.250") == 2
        && c_resolve_rev_tag("not-an-ip") == 1
        && check_all_empty("missing.zed.test")
        && c_resolve_host_tag("missing.zed.test") == 2
        && check_all_empty("loop-self.zed.test")
        && c_resolve_host_tag("loop-self.zed.test") == 5
        && c_resolve_host_tag("loop-cname.zed.test") == 5;

    rc = if !ok_fast { 21 } else if !ok_udp { 22 } else if !ok_adv { 23 } else { 0 };
    _w = writeStdout(if rc == 0 { "ZED_64I_CABI_LIVE_DNS_OK\\n" } else { "ZED_64I_CABI_LIVE_DNS_FAIL\\n" });
    rc
}
"""

CABI_WORD_LIVE_E2E_SRC = """PortCaps = [];

import rt_exports_s1_gap.s1_gap_net_dns.{s1_net_resolve_host, s1_net_resolve_reverse_word};

@foreign("c", "s1_str_eq")
local c_str_eq_raw: (a: int, b: Utf8String) -> int;

@foreign("c", "s1_rc_drop")
local c_rc_drop: (p: int) -> int;

@foreign("c", "s1_str_lit")
local c_str_lit: (p: int, n: int) -> int;

@foreign("c", "__rt_store_u8")
local c_st8: (addr: int, val: int) -> int;

@foreign("c", "s1_heap_alloc")
local c_alloc: (n: int) -> int;

local mk_s1_str(s: Utf8String) -> int {
    n = s.byte_len;
    buf = c_alloc(n + 1);
    _w = loop i {
        initial .k = 0;
        while i < n;
        _s = c_st8(buf + i, s.byte_at(i) else #outOfBounds -> 0);
        k' = k + 1;
    }.k;
    out = c_str_lit(buf, n);
    _d = c_rc_drop(buf);
    out
}

local word_host_eq(host: Utf8String, want: Utf8String) -> bool {
    hs = mk_s1_str(host);
    w = s1_net_resolve_host(hs);
    ok = w.tag == 0 && w.val != 0 && c_str_eq_raw(w.val, want) == 1;
    _d0 = c_rc_drop(hs);
    _d1 = if w.val != 0 { c_rc_drop(w.val) } else { 0 };
    ok
}

local word_rev_eq(ip: Utf8String, want: Utf8String) -> bool {
    is0 = mk_s1_str(ip);
    w = s1_net_resolve_reverse_word(is0);
    ok = w.tag == 0 && w.val != 0 && c_str_eq_raw(w.val, want) == 1;
    _d0 = c_rc_drop(is0);
    _d1 = if w.val != 0 { c_rc_drop(w.val) } else { 0 };
    ok
}

main() -> int {
    ok = word_host_eq("192.0.2.88", "192.0.2.88")
        && word_host_eq("2001:0DB8::0088", "2001:db8::88")
        && word_host_eq("hosts-box.local", "10.99.0.1")
        && word_host_eq("a-only.zed.test", "203.0.113.10")
        && word_host_eq("cname-chase.zed.test", "198.51.100.99")
        && word_host_eq("tc-big.zed.test", "198.51.100.201")
        && word_rev_eq("FD99:0000::1", "hosts-box.local")
        && word_rev_eq("203.0.113.10", "a-only.zed.test")
        && word_rev_eq("2001:db8::cafe", "aaaa-only.zed.test");
    _w = writeStdout(if ok { "ZED_64I_CABI_WORD_DNS_OK\\n" } else { "ZED_64I_CABI_WORD_DNS_FAIL\\n" });
    if ok { 0 } else { 24 }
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


def compile_and_link(
    compiler: Path,
    arc: Path,
    start_o: Path,
    zed_path: Path,
    work_dir: Path,
    name: str,
) -> Path:
    obj = work_dir / f"{name}.o"
    exe = work_dir / name
    cenv = env_without_live_zero()
    run_checked([str(compiler), "check", str(zed_path)], cwd=REPO_ROOT, env=cenv)
    run_checked([str(compiler), "emit-obj", str(zed_path), str(obj)], cwd=REPO_ROOT, env=cenv)

    # Normalize zed$entry$zed_main -> zed_main if needed via pure_zed_rt_link_helper
    sys.path.insert(0, str(SCRIPT_DIR))
    import pure_zed_rt_link_helper as link_helper  # noqa: E402

    link_helper.normalize_entry_symbols(obj, ("zed_main",))
    link_helper.link_pure_zed_static_elf([obj], exe, arc, start_o, cwd=REPO_ROOT, check=True)
    return exe


def run_native_and_valgrind(
    name: str,
    exe: Path,
    work_dir: Path,
    expected_stdout: str,
    extra_env: dict[str, str] | None = None,
) -> None:
    run_env = {"ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1"}
    if extra_env:
        run_env.update(extra_env)

    nat = subprocess.run(
        [str(exe)],
        cwd=str(work_dir),
        env=run_env,
        preexec_fn=disable_core_dumps,
        capture_output=True,
        text=True,
        timeout=60,
    )
    if nat.returncode != 0 or nat.stdout != expected_stdout or nat.stderr != "":
        raise AssertionError(
            f"[{name}] native strict failed: rc={nat.returncode}\n"
            f"stdout={nat.stdout!r}\nstderr={nat.stderr!r}"
        )

    vg = subprocess.run(
        [
            str(VALGRIND_BIN),
            "--tool=memcheck",
            "--leak-check=full",
            "--show-leak-kinds=all",
            "--track-origins=yes",
            "--error-exitcode=99",
            str(exe),
        ],
        cwd=str(work_dir),
        env=run_env,
        preexec_fn=disable_core_dumps,
        capture_output=True,
        text=True,
        timeout=180,
    )
    if vg.returncode != 0 or vg.stdout != expected_stdout:
        raise AssertionError(
            f"[{name}] Valgrind failed: rc={vg.returncode}\nstdout={vg.stdout!r}\nstderr={vg.stderr}"
        )
    if "ERROR SUMMARY: 0 errors from 0 contexts" not in vg.stderr:
        raise AssertionError(f"[{name}] Valgrind errors != 0:\n{vg.stderr}")
    if "All heap blocks were freed -- no leaks are possible" not in vg.stderr and (
        "definitely lost: 0 bytes in 0 blocks" not in vg.stderr
    ):
        raise AssertionError(f"[{name}] Valgrind leaks != 0:\n{vg.stderr}")
    print(f"  PASS {name}: native strict rc=0 + valgrind rc=0 (0 errors, 0 leaks)", flush=True)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--compiler", type=Path, default=Path("/tmp/s1_v25"))
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args(argv)

    if not VALGRIND_BIN.is_file() or not os.access(VALGRIND_BIN, os.X_OK):
        raise RuntimeError(f"Valgrind binary not found: {VALGRIND_BIN}")
    if not args.compiler.is_file() or not os.access(args.compiler, os.X_OK):
        raise RuntimeError(f"Compiler not executable: {args.compiler}")

    audit_dns_sources(args.compiler)

    td = Path(tempfile.mkdtemp(prefix="zed_64i_dns_vg_"))
    srv: LoopbackMockDnsServer | None = None
    try:
        rt_dir = td / "rt"
        arc, start_o = build_pure_rt(args.compiler, rt_dir, jobs=args.jobs)

        # [3/5] Standalone RTG suite `os_net_dns_rtg_tests.zed`
        print("[3/5] Running standalone RTG suite os_net_dns_rtg_tests.zed...", flush=True)
        rtg_exe = compile_and_link(
            args.compiler,
            arc,
            start_o,
            REPO_ROOT / "zed/prelude/rt_os/os_net_dns_rtg_tests.zed",
            td,
            "os_net_dns_rtg_tests",
        )
        run_native_and_valgrind("os_net_dns_rtg_tests", rtg_exe, td, "ZED_64I_OS_NET_DNS_RTG_OK\n")

        # [4/5] Live loopback UDP + TCP mock-DNS E2E (both pure-Zed `os_net_dns` AND `@export_c` C-ABI)
        print("[4/5] Running live loopback UDP+TCP mock-DNS E2E suites...", flush=True)
        srv = LoopbackMockDnsServer()
        srv.start()

        hosts_file = td / "hosts"
        hosts_file.write_text(
            "# agy64i mock hosts\n"
            "10.99.0.1 hosts-box.local hosts-alias\n"
            "fd99::1 hosts-box.local\n",
            encoding="utf-8",
        )
        resolv_file = td / "resolv.conf"
        resolv_file.write_text(
            f"; agy64i mock resolv.conf\n"
            f"nameserver 127.0.0.1:{srv.port}\n"
            f"search search.zed.test\n"
            f"options ndots:2 timeout:2 attempts:2\n",
            encoding="utf-8",
        )

        # Symlink `td/rt_os -> zed/prelude/rt_os` so temporary live harness resolves `import rt_os.*`
        # without writing anything into the repository worktree.
        (td / "rt_os").symlink_to(REPO_ROOT / "zed/prelude/rt_os")
        os_live_zed = td / "dns_os_live_e2e.zed"
        os_live_zed.write_text(build_os_live_e2e_src(hosts_file, resolv_file, srv.port), encoding="utf-8")
        os_live_exe = compile_and_link(args.compiler, arc, start_o, os_live_zed, td, "dns_os_live_e2e")
        run_native_and_valgrind("dns_os_live_e2e", os_live_exe, td, "ZED_64I_OS_LIVE_DNS_OK\n")

        cabi_live_zed = td / "dns_cabi_live_e2e.zed"
        cabi_live_zed.write_text(CABI_LIVE_E2E_SRC, encoding="utf-8")
        cabi_live_exe = compile_and_link(args.compiler, arc, start_o, cabi_live_zed, td, "dns_cabi_live_e2e")
        # Assert dns_cabi_live_e2e.o references all 5 @export_c DNS symbols from libzed_rt_pure_full.a.
        nm_u = run_checked(["nm", "-u", str(td / "dns_cabi_live_e2e.o")], cwd=REPO_ROOT).stdout
        undefs = {parts[1] for ln in nm_u.splitlines() if len(parts := ln.split()) == 2 and parts[0] == "U"}
        missing_u = [s for s in REQUIRED_EXPORT_C_SYMS if s not in undefs]
        if missing_u:
            raise AssertionError(f"dns_cabi_live_e2e.o missing live undef refs to {missing_u}")
        cabi_env = {
            "ZED_DNS_HOSTS_FILE": str(hosts_file),
            "ZED_DNS_RESOLV_CONF": str(resolv_file),
            "ZED_DNS_PORT": str(srv.port),
            "ZED_DNS_TIMEOUT_MS": "2000",
        }
        run_native_and_valgrind(
            "dns_cabi_live_e2e", cabi_live_exe, td, "ZED_64I_CABI_LIVE_DNS_OK\n", extra_env=cabi_env
        )

        # Also exercise full 2-word (rax=0, rdx=S1Str*) return paths of s1_net_resolve_host & reverse_word.
        (td / "rt_exports_s1_gap").symlink_to(REPO_ROOT / "zed/prelude/rt_exports_s1_gap")
        cabi_word_zed = td / "dns_cabi_word_live_e2e.zed"
        cabi_word_zed.write_text(CABI_WORD_LIVE_E2E_SRC, encoding="utf-8")
        cabi_word_exe = compile_and_link(
            args.compiler, arc, start_o, cabi_word_zed, td, "dns_cabi_word_live_e2e"
        )
        run_native_and_valgrind(
            "dns_cabi_word_live_e2e", cabi_word_exe, td, "ZED_64I_CABI_WORD_DNS_OK\n", extra_env=cabi_env
        )

        # Verify server actually observed both UDP and TCP (TC=1 fallback) traffic across both suites.
        if srv.udp_count < 20 or srv.tcp_count < 4:
            raise AssertionError(
                f"Expected live loopback UDP (>=20) and TC=1 TCP fallback (>=4) queries, "
                f"got udp={srv.udp_count} tcp={srv.tcp_count}"
            )
        print(
            f"  PASS mock-DNS loopback telemetry: udp_queries={srv.udp_count} "
            f"tcp_fallback_queries={srv.tcp_count} port=127.0.0.1:{srv.port}",
            flush=True,
        )

        # [5/5] Armed leak negative control (rc=86) + zero vgcore check
        leak_zed = td / "neg_leak_trap.zed"
        leak_zed.write_text(LEAK_TRAP_SRC, encoding="utf-8")
        leak_exe = compile_and_link(args.compiler, arc, start_o, leak_zed, td, "neg_leak_trap")
        leak_proc = subprocess.run(
            [str(leak_exe)],
            cwd=str(td),
            env={"ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1"},
            preexec_fn=disable_core_dumps,
            capture_output=True,
            text=True,
            timeout=60,
        )
        if leak_proc.returncode != 86:
            raise AssertionError(f"Leak negative control expected rc=86, got rc={leak_proc.returncode}")
        print("[5/5] Armed leak negative control PASS (rc=86 under ZED_S1_VERIFY_LIVE_ZERO=1)", flush=True)

        vgcores = list(REPO_ROOT.glob("vgcore.*")) + list(td.rglob("vgcore.*"))
        if vgcores:
            raise AssertionError(f"Unexpected vgcore files detected: {vgcores}")
    finally:
        if srv is not None:
            srv.stop()
        shutil.rmtree(td, ignore_errors=True)

    print("PASS: agy64i pure-Zed RFC-1035 DNS resolver native strict + Valgrind gate CLEAN (0 errors, 0 leaks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
