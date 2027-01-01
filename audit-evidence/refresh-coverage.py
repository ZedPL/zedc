"""Inventory the specified Git tree and union direct review receipts for matching blobs."""
import argparse
import csv
import re
import subprocess
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
RANGE_FIELDS = ("physical_ranges", "reviewed_lines", "lines_read", "lines")
SOURCE = set("zed lean c h cpp hpp rs go js mjs cjs ts tsx py sh bash ps1 rb asm s wat lua nix".split())


def read_receipts():
    receipts = defaultdict(list)
    for table in sorted(HERE.glob("*.tsv")):
        if table.name in {"coverage.tsv", "external-stdlib.tsv"}:
            continue
        with table.open(newline="") as source:
            reader = csv.DictReader(source, delimiter="\t")
            field = next((key for key in RANGE_FIELDS if key in reader.fieldnames), None)
            if field is None or "git_blob" not in reader.fieldnames:
                continue
            for row in reader:
                for span in re.split(r"[,;]", row[field]):
                    match = re.fullmatch(r"(\d+)(?:-(\d+))?", span.strip())
                    if not match:
                        raise ValueError((table, reader.line_num, span))
                    lo = int(match[1])
                    hi = int(match[2] or match[1])
                    receipts[row["path"], row["git_blob"]].append((lo, hi))
    return receipts


def summarize(spans, length):
    merged = []
    for lo, hi in sorted(spans):
        if not 1 <= lo <= hi <= length:
            raise ValueError(f"receipt {lo}-{hi} outside 1-{length}")
        if merged and lo <= merged[-1][1] + 1:
            merged[-1][1] = max(merged[-1][1], hi)
        else:
            merged.append([lo, hi])
    return ",".join(f"{lo}-{hi}" for lo, hi in merged), sum(b-a+1 for a,b in merged)


def inventory(revision, output):
    receipts = read_receipts()
    entries = subprocess.check_output(["git", "ls-tree", "-rz", revision], cwd=ROOT)
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(("path", "git_blob", "kind", "physical_lines", "direct_review_ranges", "reviewed", "outstanding"))
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as blobs:
        for entry in entries.rstrip(b"\0").split(b"\0"):
            metadata, path_bytes = entry.split(b"\t", 1)
            mode, kind, oid = metadata.decode().split()
            path = path_bytes.decode()
            if path.startswith("audit-evidence/") or path == "CODEX_AUDIT.md":
                continue
            if kind != "blob":
                writer.writerow((path, oid, kind, "", "", "", ""))
                continue
            blobs.stdin.write(oid.encode() + b"\n")
            blobs.stdin.flush()
            size = int(blobs.stdout.readline().split()[-1])
            data = blobs.stdout.read(size)
            if len(data) != size or blobs.stdout.read(1) != b"\n":
                raise ValueError(f"incomplete Git blob {oid}")
            if b"\0" in data:
                writer.writerow((path, oid, "binary", "", "", "", ""))
                continue
            length = data.count(b"\n") + bool(data and not data.endswith(b"\n"))
            extension = Path(path).suffix.lower().lstrip(".")
            classification = "source" if extension in SOURCE or data.startswith(b"#!") else "text"
            if mode == "120000":
                classification = "symlink"
            try:
                spans, reviewed = summarize(receipts[path, oid], length)
            except ValueError as error:
                raise ValueError(f"{path}: {error}") from error
            writer.writerow((path, oid, classification, length, spans, reviewed, length-reviewed))
        blobs.stdin.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with args.output.open("w", newline="") as output:
        inventory(args.revision, output)
