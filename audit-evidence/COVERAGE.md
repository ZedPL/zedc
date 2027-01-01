# Review coverage

Project tree inspected at `62308f77c538482d268570d49ad20c2be9f1a9ff`. Each row in `coverage.tsv` identifies the Git object, physical line count, union of directly reviewed ranges and outstanding count. Coverage uses matching file contents only. Compiler checks and execution results have separate receipts. The audit report and its evidence directory are excluded. External libzed has its own ledger.

| Kind | Files | Physical lines | Directly reviewed lines |
|---|---:|---:|---:|
| binary | 4 | 0 | 0 |
| source | 21,266 | 8,648,283 | 166,271 |
| text | 2,161 | 83,751 | 1,902 |

Recreate the inventory using `python3 audit-evidence/refresh-coverage.py 62308f77c538482d268570d49ad20c2be9f1a9ff /tmp/coverage.tsv` with the receipts from this checkpoint.
