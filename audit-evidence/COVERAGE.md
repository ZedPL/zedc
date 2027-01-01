# Review coverage

Project tree inspected at `7bec3fde79e43b01c837686235d8a669199b2320`. Each row in `coverage.tsv` identifies the Git object, physical line count, union of directly reviewed ranges and outstanding count. Coverage uses matching file contents only. Compiler checks and execution results have separate receipts. The audit report and its evidence directory are excluded. External libzed has its own ledger.

| Kind | Files | Physical lines | Directly reviewed lines |
|---|---:|---:|---:|
| binary | 4 | 0 | 0 |
| source | 21,210 | 8,646,187 | 118,509 |
| text | 2,159 | 83,679 | 1,861 |

Recreate the inventory using `python3 audit-evidence/refresh-coverage.py 7bec3fde79e43b01c837686235d8a669199b2320 /tmp/coverage.tsv` with the receipts from this checkpoint.
