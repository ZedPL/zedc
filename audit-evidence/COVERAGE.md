# Review coverage

Project tree inspected at `3936dd9a1b688f0ae84aefab51f7bd727fd784a5`. Each row in `coverage.tsv` identifies the Git object, physical line count, union of directly reviewed ranges and outstanding count. Coverage uses matching file contents only. Compiler checks and execution results have separate receipts. The audit report and its evidence directory are excluded. External libzed has its own ledger.

| Kind | Files | Physical lines | Directly reviewed lines |
|---|---:|---:|---:|
| binary | 4 | 0 | 0 |
| source | 21,233 | 8,646,674 | 140,100 |
| text | 2,160 | 83,683 | 1,861 |

Recreate the inventory using `python3 audit-evidence/refresh-coverage.py 3936dd9a1b688f0ae84aefab51f7bd727fd784a5 /tmp/coverage.tsv` with the receipts from this checkpoint.
