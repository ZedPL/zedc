# Review coverage

Project tree inspected at `efd2170429da833dc18ad37a6ec4f8e54eb30db2`. Each row in `coverage.tsv` identifies the Git object, physical line count, union of directly reviewed ranges and outstanding count. Coverage uses matching file contents only. Compiler checks and execution results have separate receipts. The audit report and its evidence directory are excluded. External libzed has its own ledger.

| Kind | Files | Physical lines | Directly reviewed lines |
|---|---:|---:|---:|
| binary | 4 | 0 | 0 |
| source | 21,268 | 8,648,332 | 168,487 |
| text | 2,161 | 83,751 | 1,902 |

Recreate the inventory using `python3 audit-evidence/refresh-coverage.py efd2170429da833dc18ad37a6ec4f8e54eb30db2 /tmp/coverage.tsv` with the receipts from this checkpoint.
