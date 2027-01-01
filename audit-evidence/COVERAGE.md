# Review coverage

Project tree inspected at `f463fc32a9cd89371383e7aa0481d56247868e88`. Each row in `coverage.tsv` identifies the Git object, physical line count, union of directly reviewed ranges and outstanding count. Coverage uses matching file contents only. Compiler checks and execution results have separate receipts. The audit report and its evidence directory are excluded. External libzed has its own ledger.

| Kind | Files | Physical lines | Directly reviewed lines |
|---|---:|---:|---:|
| binary | 4 | 0 | 0 |
| source | 21,097 | 8,638,220 | 113,189 |
| text | 2,155 | 129,273 | 1,604 |

Recreate the inventory using `python3 audit-evidence/refresh-coverage.py f463fc32a9cd89371383e7aa0481d56247868e88 /tmp/coverage.tsv` with the receipts from this checkpoint.
