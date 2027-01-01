# Review coverage

Project tree inspected at `47dfc158773b4f4f290b2e209cc2a8daf87ee5e0`. Each row in `coverage.tsv` identifies the Git object, physical line count, union of directly reviewed ranges and outstanding count. Coverage uses matching file contents only. Compiler checks and execution results have separate receipts. The audit report and its evidence directory are excluded. External libzed has its own ledger.

| Kind | Files | Physical lines | Directly reviewed lines |
|---|---:|---:|---:|
| binary | 4 | 0 | 0 |
| source | 21,029 | 8,636,445 | 37,930 |
| text | 2,145 | 129,228 | 204 |

Recreate the inventory using `python3 audit-evidence/refresh-coverage.py 47dfc158773b4f4f290b2e209cc2a8daf87ee5e0 /tmp/coverage.tsv` with the receipts from this checkpoint.
