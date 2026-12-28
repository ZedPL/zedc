#!/usr/bin/env python3
"""Verify docs/CLI_REFERENCE.md stays synchronized with zedc_full command & option tables (D33)."""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def parse_subcmd_map() -> set[str]:
    src = (ROOT / "zed/selfhost/zedc_full/workspace_types.zed").read_text(encoding="utf-8")
    m = re.search(r"local SUBCMD_MAP\s*=\s*\{(.*?)\};", src, re.S)
    if not m:
        raise RuntimeError("SUBCMD_MAP not found in workspace_types.zed")
    return set(re.findall(r'"([^"]+)"\s*->', m.group(1)))


def main() -> int:
    subcmds = parse_subcmd_map()
    doc = (ROOT / "docs/CLI_REFERENCE.md").read_text(encoding="utf-8")
    errors: list[str] = []

    # 1. Every canonical command in SUBCMD_MAP must appear in docs/CLI_REFERENCE.md.
    canonical = sorted(c for c in subcmds if not c.startswith("-"))
    for cmd in canonical:
        if f"`{cmd}`" not in doc and f"[{cmd}]" not in doc:
            errors.append(f"implemented subcommand `{cmd}` missing from docs/CLI_REFERENCE.md")

    # 2. The 23 planned subcommands NOT in SUBCMD_MAP must be marked Planned in Section 2.
    planned_23 = [
        "abi", "bench", "check-exe", "context", "dev", "diff", "edit", "inspect",
        "kernel", "kernel-gate", "live-debug", "mem", "merge-driver", "pin", "ports",
        "repl", "replay", "rewrite", "size", "skills", "spec", "trace", "view",
    ]
    sec2_match = re.search(
        r"### Planned / Not-Yet-Implemented Subcommands.*?\n\n(.*?)\n\n---",
        doc,
        re.S,
    )
    if not sec2_match:
        errors.append("missing 'Planned / Not-Yet-Implemented Subcommands' section in docs/CLI_REFERENCE.md")
    else:
        planned_block = sec2_match.group(1)
        for cmd in planned_23:
            if cmd in subcmds:
                errors.append(f"`{cmd}` is now in SUBCMD_MAP; move it out of the Planned section")
            elif f"`{cmd}`" not in planned_block:
                errors.append(f"planned subcommand `{cmd}` missing from Section 2 Planned list")

    # 3. Verify key refused options are explicitly documented as planned.
    for flag in ("--max-heap-bytes", "--max-steps", "--sig-match", "--where-json", "--root"):
        if flag not in doc:
            errors.append(f"expected flag `{flag}` to be documented in docs/CLI_REFERENCE.md")

    if errors:
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1
    print(f"ok: CLI_REFERENCE.md synced with SUBCMD_MAP ({len(canonical)} canonical commands, {len(planned_23)} planned)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
