# Review coverage

Project tree inspected at `b9ec64d294fd7fd98acd8ec6763d417157db6f98`. Each row in `coverage.tsv` identifies the Git object, physical line count, union of directly reviewed ranges and outstanding count. Coverage uses matching file contents only. Compiler checks and execution results have separate receipts. The audit report and its evidence directory are excluded. External libzed has its own ledger.

| Kind | Files | Physical lines | Directly reviewed lines |
|---|---:|---:|---:|
| binary | 4 | 0 | 0 |
| source | 21,074 | 8,637,629 | 99,584 |
| text | 2,154 | 129,238 | 1,358 |

Recreate the inventory using `python3 audit-evidence/refresh-coverage.py b9ec64d294fd7fd98acd8ec6763d417157db6f98 /tmp/coverage.tsv` with the receipts from this checkpoint.
