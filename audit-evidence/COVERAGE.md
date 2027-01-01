# Review coverage

Project tree inspected at `eb0f775cd07a6d4493ee6db5420c2b4991b539fe`. Each row in `coverage.tsv` identifies the Git object, physical line count, union of directly reviewed ranges and outstanding count. Coverage uses matching file contents only. Compiler checks and execution results have separate receipts. The audit report and its evidence directory are excluded. External libzed has its own ledger.

| Kind | Files | Physical lines | Directly reviewed lines |
|---|---:|---:|---:|
| binary | 4 | 0 | 0 |
| source | 21,015 | 8,636,083 | 26,383 |
| text | 2,145 | 129,171 | 320 |

Recreate the inventory using `python3 audit-evidence/refresh-coverage.py eb0f775cd07a6d4493ee6db5420c2b4991b539fe /tmp/coverage.tsv` with the receipts from this checkpoint.
