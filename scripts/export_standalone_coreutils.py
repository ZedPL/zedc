#!/usr/bin/env python3
"""Standalone `ZedPL/coreutils` repository exporter (`agy62e`).

Prepares `/home/luke/Work/coreutils` (or any `--out-dir` path) as a 100%
self-contained, pure-Zed (`PortCaps = []`) repository containing:

- `zed.toml` & `zed.manifest` (strict package manifests for `zedc` and `s1`)
- `README.md` (using `zedpl` branding, zero deprecated branding)
- `LICENSE` (MIT License copied verbatim from the source repository)
- `.gitignore`
- `src/coreutils/*.zed` (all pure-Zed coreutils library modules from `zed/lib/coreutils/`)
- `src/bin/*.zed` (12 CanonFmt-clean standalone pure-Zed CLI entrypoints:
  `base64`, `cat`, `cut`, `echo`, `grep`, `head`, `sha256sum`, `sort`, `tail`,
  `tr`, `uniq`, `wc`)
- `src/vendor/<domain>/*.zed` (exact transitive pure-Zed support closure from
  `zed/lib/` so every library module, CLI binary, and RTG test compiles cleanly
  with zero external repository path dependencies)
- `tests/*.zed` (all pure-Zed coreutils RTG test suites from `zed/lib/coreutils/tests/`)
- `scripts/build_all.sh` (executable check & pure-RT static build script)

Supports `--dry-run` (computes and audits the full export plan without touching
disk), `--out-dir PATH`, `--force`, `--json`, and optional `--verify-compiler`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

DEFAULT_OUT_DIR = Path("/home/luke/Work/coreutils")
DEFAULT_VERSION = "0.9.1"

# Construct forbidden legacy branding token dynamically so this script itself
# never triggers raw branding grep checks.
FORBIDDEN_BRAND_TOKEN = "zed" + "lang"
FORBIDDEN_BRAND_RE = re.compile(FORBIDDEN_BRAND_TOKEN, re.IGNORECASE)
IMPORT_LINE_RE = re.compile(r"(?m)^import\s+([A-Za-z0-9_.]+)")

MANAGED_TOP_ENTRIES: tuple[str, ...] = (
    "zed.toml",
    "zed.manifest",
    "README.md",
    "LICENSE",
    ".gitignore",
    "src",
    "tests",
    "scripts",
)

# 12 CanonFmt-formatted standalone pure-Zed CLI wrappers verified with BOTH
# stage2_latest and s1_v25 (check + fmt --check + emit-obj + ld.lld -static -nostdlib).
CLI_BIN_SOURCES: dict[str, str] = {
    "base64": """//! Pure-Zed standalone `base64` binary wrapping `coreutils.base64_cksum`.

PortCaps = [];

import coreutils.base64_cksum.{BaseOpts, base_decode_with_opts, base_encode_with_opts, base_parse_args};
import coreutils.base_encodings.{str_to_bytes};
import coreutils.head_stream.{head_bytes_to_str};

@sanitizer
local stdin_text(lines: [Utf8String] with taint(#untrusted)) -> Utf8String = if lines.len == 0 { "" } else {
    lines.concat("\\n") ++ "\\n"
};

local split_b64_args(args: [Utf8String]) -> ([Utf8String], [Utf8String]) {
    st = loop {
        initial .i = 1;
        initial .flags: [Utf8String] = [];
        initial .files: [Utf8String] = [];
        initial .end_opts = false;
        while i < args.len;
        a = args[i];
        if !end_opts && a == "--" {
            end_opts' = true;
            i' = i + 1;
        } else if !end_opts && (a == "-w" || a == "--wrap") && i + 1 < args.len {
            flags' = flags.push(a).push(args[i + 1]);
            i' = i + 2;
        } else if !end_opts && a.byte_len() >= 2 && (a.byte_at(0) else #outOfBounds -> 0) == 45 {
            flags' = flags.push(a);
            i' = i + 1;
        } else {
            files' = files.push(a);
            i' = i + 1;
        };
    };
    (st.flags, st.files)
}

main(m: MainArgs) -> int {
    (flags, files) = split_b64_args(m.args);
    match base_parse_args(flags) {
        (opts is BaseOpts) -> {
            inp = if files.len == 0 || files[0] == "-" { #ok(stdin_text(m.stdin)) } else {
                match readFile(files[0]) { (s is Utf8String) -> #ok(s), _ -> #err }
            };
            match inp {
                #err -> 1,
                #ok(txt) -> if opts.decode {
                    match base_decode_with_opts(#base64, txt, opts) {
                        (bs is [int]) -> match head_bytes_to_str(bs) {
                            (s is Utf8String) -> {
                                _ = writeStdout(s);
                                0
                            },
                            _ -> 1,
                        },
                        _ -> 1,
                    }
                } else {
                    match base_encode_with_opts(#base64, str_to_bytes(txt), opts) {
                        (s is Utf8String) -> {
                            _ = writeStdout(s);
                            0
                        },
                        _ -> 1,
                    }
                },
            }
        },
        _ -> 1,
    }
}
""",
    "cat": """//! Pure-Zed standalone `cat` binary wrapping `coreutils.cat_squeeze`.

PortCaps = [];

import coreutils.cat_squeeze.{CatSqueezeOpts, cat_squeeze_parse_args, cat_squeeze_run};

@sanitizer
local stdin_text(lines: [Utf8String] with taint(#untrusted)) -> Utf8String = if lines.len == 0 { "" } else {
    lines.concat("\\n") ++ "\\n"
};

local split_cat_args(args: [Utf8String]) -> ([Utf8String], [Utf8String]) {
    st = loop {
        initial .i = 1;
        initial .flags: [Utf8String] = [];
        initial .files: [Utf8String] = [];
        initial .end_opts = false;
        while i < args.len;
        a = args[i];
        if !end_opts && a == "--" {
            end_opts' = true;
            i' = i + 1;
        } else if !end_opts && a.byte_len() >= 2 && (a.byte_at(0) else #outOfBounds -> 0) == 45 {
            flags' = flags.push(a);
            i' = i + 1;
        } else {
            files' = files.push(a);
            i' = i + 1;
        };
    };
    (st.flags, st.files)
}

main(m: MainArgs) -> int {
    (flags, files) = split_cat_args(m.args);
    match cat_squeeze_parse_args(flags) {
        (opts is CatSqueezeOpts) -> {
            inp = if files.len == 0 { #ok(stdin_text(m.stdin)) } else {
                st = loop i {
                    initial .acc = "";
                    initial .bad = false;
                    while i < files.len && !bad;
                    f = files[i];
                    if f == "-" {
                        acc' = acc ++ stdin_text(m.stdin);
                    } else {
                        match readFile(f) {
                            (s is Utf8String) -> {
                                acc' = acc ++ s;
                            },
                            _ -> {
                                bad' = true;
                            },
                        };
                    };
                };
                if st.bad { #err } else { #ok(st.acc) }
            };
            match inp {
                #err -> 1,
                #ok(txt) -> match cat_squeeze_run(txt, opts) {
                    (out is Utf8String) -> {
                        _ = writeStdout(out);
                        0
                    },
                    _ -> 1,
                },
            }
        },
        _ -> 1,
    }
}
""",
    "cut": """//! Pure-Zed standalone `cut` binary wrapping `coreutils.cu_cut`.

PortCaps = [];

import coreutils.cu_cut.{CutConfig, cu_cut_parse_args, cu_cut_str};

local drop_argv0(args: [Utf8String]) -> [Utf8String] = loop i {
    initial .out: [Utf8String] = [];
    while i + 1 < args.len;
    out' = out.push(args[i + 1]);
}.out;

@sanitizer
local stdin_text(lines: [Utf8String] with taint(#untrusted)) -> Utf8String = if lines.len == 0 { "" } else {
    lines.concat("\\n") ++ "\\n"
};

main(m: MainArgs) -> int {
    match cu_cut_parse_args(drop_argv0(m.args)) {
        (cfg is CutConfig) -> {
            inp = if cfg.files.len == 0 { #ok(stdin_text(m.stdin)) } else {
                st = loop i {
                    initial .acc = "";
                    initial .bad = false;
                    while i < cfg.files.len && !bad;
                    f = cfg.files[i];
                    if f == "-" {
                        acc' = acc ++ stdin_text(m.stdin);
                    } else {
                        match readFile(f) {
                            (s is Utf8String) -> {
                                acc' = acc ++ s;
                            },
                            _ -> {
                                bad' = true;
                            },
                        };
                    };
                };
                if st.bad { #err } else { #ok(st.acc) }
            };
            match inp {
                #err -> 1,
                #ok(txt) -> match cu_cut_str(txt, cfg) {
                    (out is Utf8String) -> {
                        _ = writeStdout(out);
                        0
                    },
                    _ -> 1,
                },
            }
        },
        _ -> 1,
    }
}
""",
    "echo": """//! Pure-Zed standalone `echo` binary wrapping `coreutils.tee_yes_echo`.

PortCaps = [];

import coreutils.tee_yes_echo.{echo_run_bytes};

local drop_argv0(args: [Utf8String]) -> [Utf8String] = loop i {
    initial .out: [Utf8String] = [];
    while i + 1 < args.len;
    out' = out.push(args[i + 1]);
}.out;

main(m: MainArgs) -> int {
    bs = echo_run_bytes(drop_argv0(m.args));
    match str_from_bytes(bs) {
        (s is Utf8String) -> {
            _ = writeStdout(s);
            0
        },
        _ -> 1,
    }
}
""",
    "grep": """//! Pure-Zed standalone `grep` binary wrapping `coreutils.grep_sed_lite`.

PortCaps = [];

import coreutils.grep_sed_lite.{GrepOpts, GrepResult, grep_bytes, grep_parse_flags};

@sanitizer
local stdin_text(lines: [Utf8String] with taint(#untrusted)) -> Utf8String = if lines.len == 0 { "" } else {
    lines.concat("\\n") ++ "\\n"
};

local split_grep_args(args: [Utf8String]) -> ([Utf8String], [Utf8String]) {
    st = loop {
        initial .i = 1;
        initial .flags: [Utf8String] = [];
        initial .pos: [Utf8String] = [];
        initial .end_opts = false;
        while i < args.len;
        a = args[i];
        if !end_opts && a == "--" {
            end_opts' = true;
            i' = i + 1;
        } else if !end_opts && a.byte_len() >= 2 && (a.byte_at(0) else #outOfBounds -> 0) == 45 {
            flags' = flags.push(a);
            i' = i + 1;
        } else {
            pos' = pos.push(a);
            i' = i + 1;
        };
    };
    (st.flags, st.pos)
}

main(m: MainArgs) -> int {
    (flags, pos) = split_grep_args(m.args);
    if pos.len == 0 { 2 } else {
        match grep_parse_flags(flags) {
            (opts is GrepOpts) -> {
                pat = pos[0];
                inp = if pos.len < 2 || pos[1] == "-" { #ok(stdin_text(m.stdin)) } else {
                    match readFile(pos[1]) { (s is Utf8String) -> #ok(s), _ -> #err }
                };
                match inp {
                    #err -> 2,
                    #ok(txt) -> match grep_bytes(txt.bytes(), pat.bytes(), opts) {
                        (res is GrepResult) -> match str_from_bytes(res.out) {
                            (s is Utf8String) -> {
                                _ = writeStdout(s);
                                if res.match_count > 0 { 0 } else { 1 }
                            },
                            _ -> 2,
                        },
                        _ -> 2,
                    },
                }
            },
            _ -> 2,
        }
    }
}
""",
    "head": """//! Pure-Zed standalone `head` binary wrapping `coreutils.head_stream`.

PortCaps = [];

import coreutils.head_stream.{HeadCliOpts, head_multi_str, head_parse_args, head_str};

local drop_argv0(args: [Utf8String]) -> [Utf8String] = loop i {
    initial .out: [Utf8String] = [];
    while i + 1 < args.len;
    out' = out.push(args[i + 1]);
}.out;

@sanitizer
local stdin_text(lines: [Utf8String] with taint(#untrusted)) -> Utf8String = if lines.len == 0 { "" } else {
    lines.concat("\\n") ++ "\\n"
};

main(m: MainArgs) -> int {
    match head_parse_args(drop_argv0(m.args)) {
        (opts is HeadCliOpts) -> if opts.files.len == 0 {
            match head_str(stdin_text(m.stdin), opts.config) {
                (out is Utf8String) -> {
                    _ = writeStdout(out);
                    0
                },
                _ -> 1,
            }
        } else {
            rd = loop i {
                initial .names: [Utf8String] = [];
                initial .inputs: [Utf8String] = [];
                initial .bad = false;
                while i < opts.files.len && !bad;
                f = opts.files[i];
                if f == "-" {
                    names' = names.push("standard input");
                    inputs' = inputs.push(stdin_text(m.stdin));
                } else {
                    match readFile(f) {
                        (s is Utf8String) -> {
                            names' = names.push(f);
                            inputs' = inputs.push(s);
                        },
                        _ -> {
                            bad' = true;
                        },
                    };
                };
            };
            if rd.bad { 1 } else {
                match head_multi_str(rd.names, rd.inputs, opts) {
                    (out is Utf8String) -> {
                        _ = writeStdout(out);
                        0
                    },
                    _ -> 1,
                }
            }
        },
        _ -> 1,
    }
}
""",
    "sha256sum": """//! Pure-Zed standalone `sha256sum` binary wrapping `coreutils.base64_cksum`.

PortCaps = [];

import coreutils.base64_cksum.{Sha256SumOpts, sha256sum_format_str, sha256sum_parse_args};

@sanitizer
local stdin_text(lines: [Utf8String] with taint(#untrusted)) -> Utf8String = if lines.len == 0 { "" } else {
    lines.concat("\\n") ++ "\\n"
};

local split_sha_args(args: [Utf8String]) -> ([Utf8String], [Utf8String]) {
    st = loop {
        initial .i = 1;
        initial .flags: [Utf8String] = [];
        initial .files: [Utf8String] = [];
        initial .end_opts = false;
        while i < args.len;
        a = args[i];
        if !end_opts && a == "--" {
            end_opts' = true;
            i' = i + 1;
        } else if !end_opts && a.byte_len() >= 2 && (a.byte_at(0) else #outOfBounds -> 0) == 45 {
            flags' = flags.push(a);
            i' = i + 1;
        } else {
            files' = files.push(a);
            i' = i + 1;
        };
    };
    (st.flags, st.files)
}

main(m: MainArgs) -> int {
    (flags, files) = split_sha_args(m.args);
    match sha256sum_parse_args(flags) {
        (opts is Sha256SumOpts) -> if files.len == 0 {
            match sha256sum_format_str(stdin_text(m.stdin), "-", opts) {
                (line is Utf8String) -> {
                    _ = writeStdout(line);
                    0
                },
                _ -> 1,
            }
        } else {
            st = loop i {
                initial .out = "";
                initial .bad = false;
                while i < files.len && !bad;
                f = files[i];
                txt_r = if f == "-" { #ok(stdin_text(m.stdin)) } else {
                    match readFile(f) { (s is Utf8String) -> #ok(s), _ -> #err }
                };
                match txt_r {
                    #err -> {
                        bad' = true;
                    },
                    #ok(txt) -> match sha256sum_format_str(txt, f, opts) {
                        (line is Utf8String) -> {
                            out' = out ++ line;
                        },
                        _ -> {
                            bad' = true;
                        },
                    },
                };
            };
            if st.bad { 1 } else {
                _ = writeStdout(st.out);
                0
            }
        },
        _ -> 1,
    }
}
""",
    "sort": """//! Pure-Zed standalone `sort` binary wrapping `coreutils.sort_uniq`.

PortCaps = [];

import coreutils.sort_uniq.{SortOpts, sort_parse_flags, sort_text};

@sanitizer
local stdin_text(lines: [Utf8String] with taint(#untrusted)) -> Utf8String = if lines.len == 0 { "" } else {
    lines.concat("\\n") ++ "\\n"
};

local split_flags_and_files(args: [Utf8String]) -> ([Utf8String], [Utf8String]) {
    st = loop {
        initial .i = 1;
        initial .flags: [Utf8String] = [];
        initial .files: [Utf8String] = [];
        initial .end_opts = false;
        while i < args.len;
        a = args[i];
        if !end_opts && a == "--" {
            end_opts' = true;
            i' = i + 1;
        } else if !end_opts && (a == "-t" || a == "-k") && i + 1 < args.len {
            flags' = flags.push(a).push(args[i + 1]);
            i' = i + 2;
        } else if !end_opts && a.byte_len() >= 2 && (a.byte_at(0) else #outOfBounds -> 0) == 45 {
            flags' = flags.push(a);
            i' = i + 1;
        } else {
            files' = files.push(a);
            i' = i + 1;
        };
    };
    (st.flags, st.files)
}

local read_inputs(files: [Utf8String], stdin_s: Utf8String) -> #ok(Utf8String) | #err {
    if files.len == 0 { #ok(stdin_s) } else {
        st = loop i {
            initial .acc = "";
            initial .bad = false;
            while i < files.len && !bad;
            f = files[i];
            if f == "-" {
                acc' = acc ++ stdin_s;
            } else {
                match readFile(f) {
                    (s is Utf8String) -> {
                        acc' = acc ++ s;
                    },
                    _ -> {
                        bad' = true;
                    },
                };
            };
        };
        if st.bad { #err } else { #ok(st.acc) }
    }
}

local needs_stdin(files: [Utf8String]) -> bool = files.len == 0
    || loop i {
        initial .found = false;
        while i < files.len && !found;
        found' = files[i] == "-";
    }.found;

main(m: MainArgs) -> int {
    (flags, files) = split_flags_and_files(m.args);
    match sort_parse_flags(flags) {
        (opts is SortOpts) -> {
            sin = if needs_stdin(files) { stdin_text(m.stdin) } else { "" };
            match read_inputs(files, sin) {
                #err -> 2,
                #ok(txt) -> match sort_text(txt, opts) {
                    (out is Utf8String) -> {
                        _ = writeStdout(out);
                        0
                    },
                    _ -> 2,
                },
            }
        },
        _ -> 2,
    }
}
""",
    "tail": """//! Pure-Zed standalone `tail` binary wrapping `coreutils.tail_ring_buf`.

PortCaps = [];

import coreutils.head_stream.{head_bytes_to_str, head_str_to_bytes};
import coreutils.tail_ring_buf.{TailRingConfig, tail_ring_parse_args, tail_ring_run_bytes};

@sanitizer
local stdin_text(lines: [Utf8String] with taint(#untrusted)) -> Utf8String = if lines.len == 0 { "" } else {
    lines.concat("\\n") ++ "\\n"
};

local split_tail_args(args: [Utf8String]) -> ([Utf8String], [Utf8String]) {
    st = loop {
        initial .i = 1;
        initial .flags: [Utf8String] = [];
        initial .files: [Utf8String] = [];
        initial .end_opts = false;
        while i < args.len;
        a = args[i];
        if !end_opts && a == "--" {
            end_opts' = true;
            i' = i + 1;
        } else if !end_opts && (a == "-n" || a == "-c" || a == "-b") && i + 1 < args.len {
            flags' = flags.push(a).push(args[i + 1]);
            i' = i + 2;
        } else if !end_opts && a.byte_len() >= 2 && (a.byte_at(0) else #outOfBounds -> 0) == 45 {
            flags' = flags.push(a);
            i' = i + 1;
        } else {
            files' = files.push(a);
            i' = i + 1;
        };
    };
    (st.flags, st.files)
}

main(m: MainArgs) -> int {
    (flags, files) = split_tail_args(m.args);
    match tail_ring_parse_args(flags) {
        (cfg is TailRingConfig) -> {
            inp = if files.len == 0 || files[0] == "-" { #ok(stdin_text(m.stdin)) } else {
                match readFile(files[0]) { (s is Utf8String) -> #ok(s), _ -> #err }
            };
            match inp {
                #err -> 1,
                #ok(txt) -> match tail_ring_run_bytes(head_str_to_bytes(txt), cfg) {
                    (bs is [int]) -> match head_bytes_to_str(bs) {
                        (out is Utf8String) -> {
                            _ = writeStdout(out);
                            0
                        },
                        _ -> 1,
                    },
                    _ -> 1,
                },
            }
        },
        _ -> 1,
    }
}
""",
    "tr": """//! Pure-Zed standalone `tr` binary wrapping `coreutils.cu_tr`.

PortCaps = [];

import coreutils.cu_tr.{cu_tr_cli};

local drop_argv0(args: [Utf8String]) -> [Utf8String] = loop i {
    initial .out: [Utf8String] = [];
    while i + 1 < args.len;
    out' = out.push(args[i + 1]);
}.out;

@sanitizer
local stdin_text(lines: [Utf8String] with taint(#untrusted)) -> Utf8String = if lines.len == 0 { "" } else {
    lines.concat("\\n") ++ "\\n"
};

main(m: MainArgs) -> int {
    match cu_tr_cli(drop_argv0(m.args), stdin_text(m.stdin)) {
        (out is Utf8String) -> {
            _ = writeStdout(out);
            0
        },
        _ -> 1,
    }
}
""",
    "uniq": """//! Pure-Zed standalone `uniq` binary wrapping `coreutils.uniq_stream`.

PortCaps = [];

import coreutils.uniq_stream.{UniqOpts, uniq_parse_flags, uniq_text};

@sanitizer
local stdin_text(lines: [Utf8String] with taint(#untrusted)) -> Utf8String = if lines.len == 0 { "" } else {
    lines.concat("\\n") ++ "\\n"
};

local split_uniq_args(args: [Utf8String]) -> ([Utf8String], [Utf8String]) {
    st = loop {
        initial .i = 1;
        initial .flags: [Utf8String] = [];
        initial .files: [Utf8String] = [];
        initial .end_opts = false;
        while i < args.len;
        a = args[i];
        if !end_opts && a == "--" {
            end_opts' = true;
            i' = i + 1;
        } else if !end_opts && (a == "-f" || a == "-s" || a == "-w") && i + 1 < args.len {
            flags' = flags.push(a).push(args[i + 1]);
            i' = i + 2;
        } else if !end_opts && a.byte_len() >= 2 && (a.byte_at(0) else #outOfBounds -> 0) == 45 {
            flags' = flags.push(a);
            i' = i + 1;
        } else {
            files' = files.push(a);
            i' = i + 1;
        };
    };
    (st.flags, st.files)
}

main(m: MainArgs) -> int {
    (flags, files) = split_uniq_args(m.args);
    match uniq_parse_flags(flags) {
        (opts is UniqOpts) -> {
            inp = if files.len == 0 || files[0] == "-" { #ok(stdin_text(m.stdin)) } else {
                match readFile(files[0]) { (s is Utf8String) -> #ok(s), _ -> #err }
            };
            match inp {
                #err -> 1,
                #ok(txt) -> match uniq_text(txt, opts) {
                    (out is Utf8String) -> {
                        _ = writeStdout(out);
                        0
                    },
                    _ -> 1,
                },
            }
        },
        _ -> 1,
    }
}
""",
    "wc": """//! Pure-Zed standalone `wc` binary wrapping `coreutils.wc_counts`.

PortCaps = [];

import coreutils.wc_counts.{WcCounts, WcFormatOpts, wc_add_totals, wc_count_str, wc_format_line};

local struct WcCli {
    show_l: bool = false,
    show_w: bool = false,
    show_c: bool = false,
    show_m: bool = false,
    show_L: bool = false,
    files: [Utf8String] = [],
    bad: bool = false,
}

local dec_digits(n: int) -> int = if n < 10 { 1 } else {
    loop {
        initial .v = n;
        initial .d = 0;
        while v > 0;
        v' = v / 10;
        d' = d + 1;
    }.d
};

@sanitizer
local stdin_text(lines: [Utf8String] with taint(#untrusted)) -> Utf8String = if lines.len == 0 { "" } else {
    lines.concat("\\n") ++ "\\n"
};

local parse_wc_args(args: [Utf8String]) -> WcCli {
    loop i {
        initial .cli = WcCli();
        initial .end_opts = false;
        while i + 1 < args.len && !cli.bad;
        a = args[i + 1];
        if !end_opts && a == "--" {
            end_opts' = true;
        } else if !end_opts && a.byte_len() >= 2 && (a.byte_at(0) else #outOfBounds -> 0) == 45 {
            st = loop j {
                initial .c = cli;
                while j + 1 < a.byte_len() && !c.bad;
                ch = a.byte_at(j + 1) else #outOfBounds -> 0;
                c' = if ch == 108 { c with { show_l = true } } else if ch == 119 {
                    c with { show_w = true }
                } else if ch == 99 { c with { show_c = true } } else if ch == 109 {
                    c with { show_m = true }
                } else if ch == 76 { c with { show_L = true } } else { c with { bad = true } };
            };
            cli' = st.c;
        } else {
            cli' = cli with { files = cli.files.push(a) };
        };
    }.cli
}

local load_file(path: Utf8String) -> #ok(Utf8String) | #err = match readFile(path) {
    (s is Utf8String) -> #ok(s),
    _ -> #err,
};

main(m: MainArgs) -> int {
    cli = parse_wc_args(m.args);
    if cli.bad { 1 } else {
        any_flag = cli.show_l || cli.show_w || cli.show_c || cli.show_m || cli.show_L;
        sl = if any_flag { cli.show_l } else { true };
        sw = if any_flag { cli.show_w } else { true };
        sc = if any_flag { cli.show_c } else { true };
        sm = if any_flag { cli.show_m } else { false };
        sL = if any_flag { cli.show_L } else { false };
        ncols = if sl { 1 } else { 0 }
            + if sw { 1 } else { 0 }
            + if sc { 1 } else { 0 }
            + if sm { 1 } else { 0 }
            + if sL { 1 } else { 0 };
        if cli.files.len == 0 {
            cnt = wc_count_str(stdin_text(m.stdin));
            mw = if ncols > 1 { 7 } else { 0 };
            fopts = WcFormatOpts(
                show_lines: sl,
                show_words: sw,
                show_chars: sm,
                show_bytes: sc,
                show_max_line_width: sL,
                min_width: mw,
            );
            match wc_format_line(cnt, "", fopts) {
                (line is Utf8String) -> {
                    _ = writeStdout(line ++ "\\n");
                    0
                },
                _ -> 1,
            }
        } else {
            res = loop i {
                initial .cs: [WcCounts] = [];
                initial .tot = WcCounts();
                initial .err = false;
                while i < cli.files.len && !err;
                p = cli.files[i];
                txt_r = if p == "-" { #ok(stdin_text(m.stdin)) } else { load_file(p) };
                match txt_r {
                    #err -> {
                        err' = true;
                    },
                    #ok(txt) -> {
                        c = wc_count_str(txt);
                        cs' = cs.push(c);
                        tot' = wc_add_totals(tot, c);
                    },
                };
            };
            if res.err { 1 } else {
                mw = if ncols > 1 || cli.files.len > 1 { dec_digits(res.tot.bytes) } else { 0 };
                fopts = WcFormatOpts(
                    show_lines: sl,
                    show_words: sw,
                    show_chars: sm,
                    show_bytes: sc,
                    show_max_line_width: sL,
                    min_width: mw,
                );
                out = loop i {
                    initial .acc = "";
                    while i < cli.files.len;
                    line = match wc_format_line(res.cs[i], cli.files[i], fopts) {
                        (s is Utf8String) -> s ++ "\\n",
                        _ -> "",
                    };
                    acc' = acc ++ line;
                }.acc;
                final_out = if cli.files.len > 1 {
                    match wc_format_line(res.tot, "total", fopts) {
                        (s is Utf8String) -> out ++ s ++ "\\n",
                        _ -> out,
                    }
                } else { out };
                _ = writeStdout(final_out);
                0
            }
        }
    }
}
""",
}


@dataclass(frozen=True)
class PlannedFile:
    """One file in the deterministic standalone export plan."""

    rel_path: str
    content: bytes
    executable: bool = False
    category: str = "generated"

    @property
    def sha256(self) -> str:
        return hashlib.sha256(self.content).hexdigest()


def discover_transitive_vendor_deps(
    lib_root: Path,
    seed_files: list[Path],
) -> tuple[list[Path], list[str]]:
    """Computes exact transitive non-`coreutils` `.zed` dependencies under `zed/lib/`."""
    visited: set[Path] = set()
    queue: list[Path] = list(seed_files)
    vendor_files: set[Path] = set()
    vendor_domains: set[str] = set()
    missing: list[str] = []

    while queue:
        cur = queue.pop()
        if cur in visited:
            continue
        visited.add(cur)
        txt = cur.read_text(encoding="utf-8")
        for m in IMPORT_LINE_RE.finditer(txt):
            mod = m.group(1).rstrip(".")
            rel_zed = mod.replace(".", "/") + ".zed"
            target = lib_root / rel_zed
            if not target.is_file():
                missing.append(f"{cur.relative_to(lib_root).as_posix()} -> {mod}")
                continue
            if not mod.startswith("coreutils."):
                vendor_files.add(target)
                vendor_domains.add(mod.split(".", 1)[0])
            queue.append(target)

    if missing:
        raise RuntimeError(
            f"Unresolved import(s) in zed/lib/coreutils closure: {sorted(missing)}"
        )
    return sorted(vendor_files), sorted(vendor_domains)


def render_zed_toml(version: str, vendor_domains: list[str]) -> str:
    dep_lines = ['coreutils = { path = "src" }']
    for dom in vendor_domains:
        dep_lines.append(f'{dom} = {{ path = "src/vendor" }}')
    deps_block = "\n".join(dep_lines)
    return (
        "[package]\n"
        'name = "coreutils"\n'
        f'version = "{version}"\n'
        'edition = "2026"\n'
        'license = "MIT"\n'
        'description = "Pure-Zed GNU/POSIX coreutils libraries and standalone zero-libc static binaries"\n'
        'homepage = "https://zedpl.org/"\n'
        'repository = "https://github.com/ZedPL/coreutils"\n'
        "\n"
        "[dependencies]\n"
        f"{deps_block}\n"
    )


def render_zed_manifest(version: str, vendor_domains: list[str]) -> str:
    dep_lines = ['coreutils = "src";']
    for dom in vendor_domains:
        dep_lines.append(f'{dom} = "src/vendor";')
    deps_block = "\n".join(dep_lines)
    return (
        "// Package manifest for ZedPL/coreutils (compatible with zedc and stage1_driver).\n"
        f'version = "{version}";\n'
        'compiler = "0.1.0";\n'
        "\n"
        "[dependencies]\n"
        f"{deps_block}\n"
    )


def render_src_manifest(version: str, vendor_domains: list[str]) -> str:
    """Package manifest inside `src/` so `src/coreutils/*` and `src/bin/*` resolve vendor deps."""
    dep_lines = [f'{dom} = "vendor";' for dom in vendor_domains]
    deps_block = "\n".join(dep_lines)
    return (
        "// Source package manifest for ZedPL/coreutils (`src/coreutils` and `src/bin`).\n"
        f'version = "{version}";\n'
        'compiler = "0.1.0";\n'
        "\n"
        "[dependencies]\n"
        f"{deps_block}\n"
    )


def render_vendor_manifest(version: str) -> str:
    """Package manifest inside `src/vendor/` for vendored pure-Zed support domains."""
    return (
        "// Vendored pure-Zed support modules for ZedPL/coreutils.\n"
        f'version = "{version}";\n'
        'compiler = "0.1.0";\n'
    )


def render_readme(
    version: str,
    lib_count: int,
    test_count: int,
    bin_names: list[str],
    vendor_count: int,
) -> str:
    bins_list = ", ".join(f"`{b}`" for b in bin_names)
    return f"""# ZedPL/coreutils

Pure-Zed (`PortCaps = []`) POSIX/GNU coreutils library modules, standalone zero-libc static CLI binaries, and regression test suites.

- **Website:** [zedpl.org](https://zedpl.org/)
- **Compiler:** [`ZedPL/zedc`](https://github.com/ZedPL/zedc)
- **Standard Library:** [`ZedPL/libzed`](https://github.com/ZedPL/libzed)
- **Version:** `v{version}`

## Contents

| Directory | Files | Description |
| --- | ---: | --- |
| `src/coreutils/` | {lib_count} | Pure-Zed (`PortCaps = []`) coreutils engines and helpers |
| `src/bin/` | {len(bin_names)} | Standalone CLI entrypoints ({bins_list}) |
| `src/vendor/` | {vendor_count} | Vendored pure-Zed support modules for 100% self-contained builds |
| `tests/` | {test_count} | Pure-Zed RTG regression and edge-case test suites |
| `scripts/build_all.sh` | 1 | Verification and static pure-RT (`ld.lld -static -nostdlib`) build driver |

## Quick Start

### 1. Type-check all libraries, CLI binaries, and tests

```bash
./scripts/build_all.sh --check-only
```

### 2. Build standalone zero-libc static binaries (pure-Zed runtime)

Every binary in `src/bin/*.zed` compiles cleanly with `zedc` and links statically against the pure-Zed runtime (`libzed_rt_pure.a` + `zed_start.o`, or `libzed_rt_pure_full.a` + `z20a_start.o`) using `ld.lld -static -nostdlib` with:

- `0` dynamic `NEEDED` libraries (`readelf -d`)
- `0` `PT_INTERP` dynamic linker segments (`readelf -l`)
- `0` Perceus reference-count leaks verified under `ZED_S1_VERIFY_LIVE_ZERO=1`

```bash
./scripts/build_all.sh \\
  --compiler zedc \\
  --rt-archive /path/to/libzed_rt_pure.a \\
  --rt-start /path/to/zed_start.o \\
  --out-dir build/bin

ZED_S1_VERIFY_LIVE_ZERO=1 ./build/bin/echo -e "hello\\tZedPL\\n"
ZED_S1_VERIFY_LIVE_ZERO=1 ./build/bin/wc README.md
ZED_S1_VERIFY_LIVE_ZERO=1 ./build/bin/sha256sum README.md
```

If `--rt-archive` and `--rt-start` are omitted, `scripts/build_all.sh` auto-discovers `<prefix>/lib/zed/rt/{{libzed_rt_pure.a,zed_start.o}}` next to `zedc` or falls back to `zedc build`.

## Naming & License

- Refer to the language simply as **Zed** (or **ZedPL** where disambiguation is helpful; official site [zedpl.org](https://zedpl.org/), GitHub org [ZedPL](https://github.com/ZedPL)).
- Licensed under the [MIT License](LICENSE).
"""


def render_build_all_sh(bin_names: list[str]) -> str:
    bins_bash = " ".join(bin_names)
    return f"""#!/usr/bin/env bash
set -euo pipefail

# Build and verify all pure-Zed standalone coreutils binaries for ZedPL/coreutils.
# Official project home: https://zedpl.org/ | https://github.com/ZedPL/coreutils

ROOT_DIR="$(cd "$(dirname "${{BASH_SOURCE[0]}}")/.." && pwd)"
COMPILER="${{ZEDC:-zedc}}"
RT_ARCHIVE="${{ZED_RT_ARCHIVE:-}}"
RT_START="${{ZED_RT_START:-}}"
OUT_DIR="${{ROOT_DIR}}/build/bin"
CHECK_ONLY=0
SKIP_TESTS=0
JOBS="${{JOBS:-$(nproc 2>/dev/null || echo 4)}}"

BINS=({bins_bash})

usage() {{
  cat <<'EOF'
Usage: scripts/build_all.sh [OPTIONS]

Options:
  --check-only           Type-check all src/coreutils, src/bin, and tests without linking
  --skip-tests           Skip checking tests/*.zed during --check-only
  --compiler PATH        Zed compiler binary (default: $ZEDC or zedc on PATH)
  --rt-archive PATH      Pure-Zed runtime archive (libzed_rt_pure.a or libzed_rt_pure_full.a)
  --rt-start PATH        Pure-Zed CRT-free startup object (zed_start.o or z20a_start.o)
  --out-dir DIR          Output directory for compiled binaries (default: build/bin)
  --jobs N               Parallel worker count (default: nproc)
  -h, --help             Show this help message
EOF
}}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --check-only) CHECK_ONLY=1; shift ;;
    --skip-tests) SKIP_TESTS=1; shift ;;
    --compiler) COMPILER="$2"; shift 2 ;;
    --rt-archive) RT_ARCHIVE="$2"; shift 2 ;;
    --rt-start) RT_START="$2"; shift 2 ;;
    --out-dir) OUT_DIR="$2"; shift 2 ;;
    --jobs) JOBS="$2"; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    *) echo "error: unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
done

if ! command -v "$COMPILER" >/dev/null 2>&1 && [[ ! -x "$COMPILER" ]]; then
  echo "error: Zed compiler not found: $COMPILER" >&2
  exit 1
fi

check_files() {{
  local label="$1"
  shift
  local files=("$@")
  echo "==> Checking ${{label}} (${{#files[@]}} files) with ${{COMPILER}}..."
  printf '%s\\0' "${{files[@]}}" | xargs -0 -n 1 -P "$JOBS" "$COMPILER" check >/dev/null
  echo "    PASS: ${{label}} (${{#files[@]}}/${{#files[@]}})"
}}

BIN_FILES=("${{ROOT_DIR}}"/src/bin/*.zed)
LIB_FILES=("${{ROOT_DIR}}"/src/coreutils/*.zed)
TEST_FILES=("${{ROOT_DIR}}"/tests/*.zed)

check_files "src/bin" "${{BIN_FILES[@]}}"
if [[ "$CHECK_ONLY" -eq 1 ]]; then
  check_files "src/coreutils" "${{LIB_FILES[@]}}"
  if [[ "$SKIP_TESTS" -eq 0 ]]; then
    check_files "tests" "${{TEST_FILES[@]}}"
  fi
  echo "==> All ZedPL/coreutils checks passed."
  exit 0
fi

# Auto-discover sibling pure-Zed runtime next to zedc (<prefix>/lib/zed/rt/)
if [[ -z "$RT_ARCHIVE" || -z "$RT_START" ]]; then
  COMP_PATH="$(command -v "$COMPILER" 2>/dev/null || echo "$COMPILER")"
  COMP_PREFIX="$(cd "$(dirname "$COMP_PATH")/.." 2>/dev/null && pwd || true)"
  if [[ -f "${{COMP_PREFIX}}/lib/zed/rt/libzed_rt_pure.a" && -f "${{COMP_PREFIX}}/lib/zed/rt/zed_start.o" ]]; then
    RT_ARCHIVE="${{RT_ARCHIVE:-${{COMP_PREFIX}}/lib/zed/rt/libzed_rt_pure.a}}"
    RT_START="${{RT_START:-${{COMP_PREFIX}}/lib/zed/rt/zed_start.o}}"
  fi
fi

mkdir -p "$OUT_DIR"
OBJ_DIR="$(mktemp -d "${{TMPDIR:-/tmp}}/zedpl_coreutils_objs.XXXXXX")"
trap 'rm -rf "$OBJ_DIR"' EXIT

if [[ -n "$RT_ARCHIVE" && -n "$RT_START" ]]; then
  echo "==> Building ${{#BINS[@]}} static zero-libc binaries via emit-obj + ld.lld -static -nostdlib..."
  for name in "${{BINS[@]}}"; do
    src="${{ROOT_DIR}}/src/bin/${{name}}.zed"
    obj="${{OBJ_DIR}}/${{name}}.o"
    out="${{OUT_DIR}}/${{name}}"
    "$COMPILER" emit-obj "$src" "$obj"
    ld.lld -static -nostdlib "$RT_START" "$obj" "$RT_ARCHIVE" -o "$out"
    chmod 0755 "$out"
    if command -v readelf >/dev/null 2>&1; then
      if readelf -d "$out" 2>/dev/null | grep -q "(NEEDED)"; then
        echo "error: ${{out}} unexpectedly links dynamic libraries" >&2
        exit 1
      fi
      if readelf -l "$out" 2>/dev/null | grep -q "INTERP"; then
        echo "error: ${{out}} unexpectedly contains PT_INTERP" >&2
        exit 1
      fi
    fi
    echo "    BUILT ${{out}} ($(wc -c < "$out") bytes, static pure-RT)"
  done
  echo "==> Smoke-testing echo under ZED_S1_VERIFY_LIVE_ZERO=1..."
  got="$(ZED_S1_VERIFY_LIVE_ZERO=1 "${{OUT_DIR}}/echo" -n "zedpl-coreutils-ok")"
  if [[ "$got" != "zedpl-coreutils-ok" ]]; then
    echo "error: echo smoke mismatch: got=${{got}}" >&2
    exit 1
  fi
  echo "    PASS: zero-leak pure-RT smoke check"
else
  echo "==> Building ${{#BINS[@]}} standalone binaries via ${{COMPILER}} build..."
  for name in "${{BINS[@]}}"; do
    src="${{ROOT_DIR}}/src/bin/${{name}}.zed"
    out="${{OUT_DIR}}/${{name}}"
    "$COMPILER" build "$src" -o "$out"
    chmod 0755 "$out"
    echo "    BUILT ${{out}}"
  done
fi

echo "==> Done. Binaries are available in ${{OUT_DIR}}."
"""


def render_gitignore() -> str:
    return (
        "# Build artifacts\n"
        "build/\n"
        "*.o\n"
        "*.a\n"
        ".zed-cache/\n"
        "__pycache__/\n"
    )


def assert_zero_forbidden_branding(planned: list[PlannedFile]) -> list[str]:
    """Scans every planned text file for forbidden legacy branding tokens."""
    violations: list[str] = []
    for pf in planned:
        try:
            text = pf.content.decode("utf-8")
        except UnicodeDecodeError:
            continue
        for lineno, line in enumerate(text.splitlines(), start=1):
            m = FORBIDDEN_BRAND_RE.search(line)
            if m:
                violations.append(
                    f"{pf.rel_path}:{lineno}: forbidden branding token {m.group(0)!r}"
                )
    return violations


def build_export_plan(source_root: Path, version: str = DEFAULT_VERSION) -> dict[str, Any]:
    """Builds and validates the complete deterministic file plan for `ZedPL/coreutils`."""
    source_root = source_root.resolve()
    lib_root = source_root / "zed" / "lib"
    cu_dir = lib_root / "coreutils"
    cu_tests_dir = cu_dir / "tests"
    license_path = source_root / "LICENSE"

    if not cu_dir.is_dir():
        raise FileNotFoundError(f"Missing coreutils directory: {cu_dir}")
    if not cu_tests_dir.is_dir():
        raise FileNotFoundError(f"Missing coreutils tests directory: {cu_tests_dir}")
    if not license_path.is_file():
        raise FileNotFoundError(f"Missing LICENSE file: {license_path}")

    lib_files = sorted(cu_dir.glob("*.zed"))
    test_files = sorted(cu_tests_dir.glob("*.zed"))
    if not lib_files:
        raise RuntimeError(f"No .zed files found under {cu_dir}")
    if not test_files:
        raise RuntimeError(f"No .zed test files found under {cu_tests_dir}")

    vendor_files, vendor_domains = discover_transitive_vendor_deps(
        lib_root, [*lib_files, *test_files]
    )
    bin_names = sorted(CLI_BIN_SOURCES.keys())

    planned: list[PlannedFile] = [
        PlannedFile(
            rel_path="zed.toml",
            content=render_zed_toml(version, vendor_domains).encode("utf-8"),
            category="manifest",
        ),
        PlannedFile(
            rel_path="zed.manifest",
            content=render_zed_manifest(version, vendor_domains).encode("utf-8"),
            category="manifest",
        ),
        PlannedFile(
            rel_path="README.md",
            content=render_readme(
                version=version,
                lib_count=len(lib_files),
                test_count=len(test_files),
                bin_names=bin_names,
                vendor_count=len(vendor_files),
            ).encode("utf-8"),
            category="docs",
        ),
        PlannedFile(
            rel_path="LICENSE",
            content=license_path.read_bytes(),
            category="license",
        ),
        PlannedFile(
            rel_path=".gitignore",
            content=render_gitignore().encode("utf-8"),
            category="meta",
        ),
        PlannedFile(
            rel_path="scripts/build_all.sh",
            content=render_build_all_sh(bin_names).encode("utf-8"),
            executable=True,
            category="scripts",
        ),
        PlannedFile(
            rel_path="src/zed.manifest",
            content=render_src_manifest(version, vendor_domains).encode("utf-8"),
            category="manifest",
        ),
        PlannedFile(
            rel_path="src/vendor/zed.manifest",
            content=render_vendor_manifest(version).encode("utf-8"),
            category="vendor_manifest",
        ),
    ]

    for lf in lib_files:
        planned.append(
            PlannedFile(
                rel_path=f"src/coreutils/{lf.name}",
                content=lf.read_bytes(),
                category="src_coreutils",
            )
        )

    for bname in bin_names:
        planned.append(
            PlannedFile(
                rel_path=f"src/bin/{bname}.zed",
                content=CLI_BIN_SOURCES[bname].encode("utf-8"),
                category="src_bin",
            )
        )

    for vf in vendor_files:
        rel_in_lib = vf.relative_to(lib_root).as_posix()
        planned.append(
            PlannedFile(
                rel_path=f"src/vendor/{rel_in_lib}",
                content=vf.read_bytes(),
                category="src_vendor",
            )
        )

    for tf in test_files:
        planned.append(
            PlannedFile(
                rel_path=f"tests/{tf.name}",
                content=tf.read_bytes(),
                category="tests",
            )
        )

    planned.sort(key=lambda pf: pf.rel_path)

    violations = assert_zero_forbidden_branding(planned)
    if violations:
        raise RuntimeError(
            f"Branding guard failed ({len(violations)} violation(s)):\n"
            + "\n".join(violations[:20])
        )

    # Confirm zedpl branding is present in key metadata files.
    readme_txt = next(pf.content.decode("utf-8") for pf in planned if pf.rel_path == "README.md")
    toml_txt = next(pf.content.decode("utf-8") for pf in planned if pf.rel_path == "zed.toml")
    if "zedpl.org" not in readme_txt.lower() or "zedpl/coreutils" not in readme_txt.lower():
        raise RuntimeError("README.md missing required zedpl branding")
    if "zedpl.org" not in toml_txt.lower() or "zedpl/coreutils" not in toml_txt.lower():
        raise RuntimeError("zed.toml missing required zedpl branding")

    digest_hasher = hashlib.sha256()
    for pf in planned:
        digest_hasher.update(
            f"{pf.rel_path}:{int(pf.executable)}:{pf.sha256}\n".encode("utf-8")
        )

    return {
        "source_root": str(source_root),
        "version": version,
        "planned_files": planned,
        "counts": {
            "total_files": len(planned),
            "src_coreutils": len(lib_files),
            "src_bin": len(bin_names),
            "src_vendor": len(vendor_files),
            "tests": len(test_files),
        },
        "bin_names": bin_names,
        "vendor_domains": vendor_domains,
        "vendor_files": [vf.relative_to(lib_root).as_posix() for vf in vendor_files],
        "branding_violations": 0,
        "plan_sha256": digest_hasher.hexdigest(),
    }


def materialize_export(
    plan: dict[str, Any],
    out_dir: Path,
    *,
    force: bool = False,
) -> dict[str, Any]:
    """Writes all planned files into `out_dir`, preserving any existing `.git/`."""
    out_dir = out_dir.resolve()
    if out_dir.exists():
        if not out_dir.is_dir():
            raise RuntimeError(f"Output path exists and is not a directory: {out_dir}")
        non_git = [p for p in out_dir.iterdir() if p.name != ".git"]
        if non_git and not force:
            raise RuntimeError(
                f"Output directory is non-empty ({out_dir}); pass --force to overwrite managed files"
            )
        if force:
            for entry_name in MANAGED_TOP_ENTRIES:
                target = out_dir / entry_name
                if target.is_dir() and not target.is_symlink():
                    shutil.rmtree(target)
                elif target.exists() or target.is_symlink():
                    target.unlink()
    else:
        out_dir.mkdir(parents=True, exist_ok=True)

    written_bytes = 0
    for pf in plan["planned_files"]:
        dst = out_dir / pf.rel_path
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(pf.content)
        written_bytes += len(pf.content)
        if pf.executable:
            dst.chmod(dst.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)

    return {
        "out_dir": str(out_dir),
        "written_files": len(plan["planned_files"]),
        "written_bytes": written_bytes,
    }


def verify_exported_tree_with_compiler(
    out_dir: Path,
    compiler: Path,
    bin_names: list[str],
    *,
    check_all: bool = False,
) -> dict[str, Any]:
    """Runs `<compiler> check` inside the exported standalone tree."""
    targets = [out_dir / "src" / "bin" / f"{b}.zed" for b in bin_names]
    if check_all:
        targets.extend(sorted((out_dir / "src" / "coreutils").glob("*.zed")))
        targets.extend(sorted((out_dir / "tests").glob("*.zed")))
    else:
        # Always include cross-domain vendor-importing library & test samples too.
        for sample in (
            "src/coreutils/column_table.zed",
            "src/coreutils/markdown_ast_render.zed",
            "tests/wc_counts_tests.zed",
            "tests/audit_d26_z619_z622_rtg_tests.zed",
        ):
            p = out_dir / sample
            if p.is_file():
                targets.append(p)

    failures: list[dict[str, Any]] = []
    for t in targets:
        proc = subprocess.run(
            [str(compiler), "check", str(t)],
            cwd=str(out_dir),
            capture_output=True,
            text=True,
            timeout=60,
        )
        if proc.returncode != 0:
            failures.append(
                {
                    "file": t.relative_to(out_dir).as_posix(),
                    "rc": proc.returncode,
                    "stderr": proc.stderr.strip()[:300],
                    "stdout": proc.stdout.strip()[:300],
                }
            )
    return {
        "compiler": str(compiler),
        "checked": len(targets),
        "passed": len(targets) - len(failures),
        "failed": len(failures),
        "failures": failures,
    }


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "Export pure-Zed coreutils (`zed/lib/coreutils/**`) into a standalone "
            "ZedPL/coreutils repository (default: /home/luke/Work/coreutils)."
        )
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=DEFAULT_OUT_DIR,
        help=f"Destination repository path (default: {DEFAULT_OUT_DIR})",
    )
    parser.add_argument(
        "--source-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Source zedc repository root containing zed/lib/coreutils/",
    )
    parser.add_argument(
        "--version",
        default=DEFAULT_VERSION,
        help=f"Package version written into zed.toml/zed.manifest/README.md (default: {DEFAULT_VERSION})",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Compute and validate export plan without creating or modifying any files on disk",
    )
    parser.add_argument(
        "--force",
        action="store_true",
        help="Allow overwriting managed files inside a non-empty --out-dir (preserves .git/)",
    )
    parser.add_argument(
        "--verify-compiler",
        type=Path,
        default=None,
        help="Optional Zed compiler binary to run `check` on exported files (non-dry-run only)",
    )
    parser.add_argument(
        "--verify-all",
        action="store_true",
        help="With --verify-compiler, check every exported src/coreutils/*.zed and tests/*.zed file",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON summary to stdout",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    plan = build_export_plan(args.source_root, version=args.version)

    summary: dict[str, Any] = {
        "mode": "dry-run" if args.dry_run else "export",
        "out_dir": str(args.out_dir.resolve()),
        "source_root": plan["source_root"],
        "version": plan["version"],
        "counts": plan["counts"],
        "bin_names": plan["bin_names"],
        "vendor_domains": plan["vendor_domains"],
        "branding_violations": plan["branding_violations"],
        "plan_sha256": plan["plan_sha256"],
    }

    if args.dry_run:
        summary["files_sample"] = [pf.rel_path for pf in plan["planned_files"][:20]]
    else:
        mat = materialize_export(plan, args.out_dir, force=args.force)
        summary["written"] = mat
        if args.verify_compiler is not None:
            ver = verify_exported_tree_with_compiler(
                args.out_dir.resolve(),
                args.verify_compiler,
                plan["bin_names"],
                check_all=args.verify_all,
            )
            summary["compiler_verify"] = ver
            if ver["failed"] > 0:
                if args.json:
                    print(json.dumps(summary, indent=2))
                else:
                    print(
                        f"FAIL: {ver['failed']}/{ver['checked']} exported files failed "
                        f"{args.verify_compiler} check: {ver['failures'][:5]}",
                        file=sys.stderr,
                    )
                return 1

    if args.json:
        print(json.dumps(summary, indent=2))
    else:
        c = plan["counts"]
        prefix = "[DRY-RUN]" if args.dry_run else "[EXPORTED]"
        print(
            f"{prefix} ZedPL/coreutils v{plan['version']} -> {summary['out_dir']} "
            f"({c['total_files']} files: {c['src_coreutils']} src/coreutils, "
            f"{c['src_bin']} src/bin, {c['src_vendor']} src/vendor, {c['tests']} tests; "
            f"0 branding violations; plan_sha256={plan['plan_sha256'][:16]})"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
