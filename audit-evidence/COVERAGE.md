# Review coverage

Project tree inspected at `1d9172c6a9ea6aaec03a38721a8d8a4d718afeb6`. Each row in `coverage.tsv` identifies the Git object, physical line count, union of directly reviewed ranges and outstanding count. Coverage uses matching file contents only. Compiler checks and execution results have separate receipts. The audit report and its evidence directory are excluded. External libzed has its own ledger.

| Kind | Files | Physical lines | Directly reviewed lines |
|---|---:|---:|---:|
| binary | 4 | 0 | 0 |
| source | 21,042 | 8,636,877 | 60,128 |
| text | 2,146 | 129,230 | 583 |

Recreate the inventory using `python3 audit-evidence/refresh-coverage.py 1d9172c6a9ea6aaec03a38721a8d8a4d718afeb6 /tmp/coverage.tsv` with the receipts from this checkpoint.
