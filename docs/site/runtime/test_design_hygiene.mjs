// Standalone design-document hygiene suite separated from JS/widget runtime regressions (Codex D3).
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, '../../..');
const designRoot = path.join(repoRoot, 'design');
const diagDir = path.join(repoRoot, 'zed/selfhost/diag');

async function walkMd(dir) {
  const out = [];
  for (const ent of await fs.readdir(dir, { withFileTypes: true })) {
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) out.push(...await walkMd(full));
    else if (ent.name.endsWith('.md')) out.push(full);
  }
  return out.sort();
}

async function countDiagCatalogRules() {
  const entries = (await fs.readdir(diagDir))
    .filter((f) => /^diag_catalog_part.*\.zed$/.test(f))
    .sort();
  const seen = new Set();
  const ruleRe = /\b([EWR]_[A-Z0-9_]+)\b/g;
  for (const f of entries) {
    // Rejoin multi-line `" ++ "` string literal continuations before scanning TSV catalog rows.
    const raw = await fs.readFile(path.join(diagDir, f), 'utf8');
    const txt = raw.replace(/"\s*\n\s*\+\+\s*"/g, '');
    for (const m of txt.matchAll(/rule_explain_new\(\s*"([EWR]_[A-Z0-9_]+)"/g)) {
      seen.add(m[1]);
    }
    for (const m of txt.matchAll(/(?:^|"|\\n)([EWR]_[A-Z0-9_]+)\\t/gm)) {
      seen.add(m[1]);
    }
  }
  assert.ok(ruleRe.test('E_TYPE_MISMATCH'));
  return seen.size;
}

const catalogCount = await countDiagCatalogRules();
const catalogHeader = await fs.readFile(path.join(diagDir, 'diag_catalog.zed'), 'utf8');
const declaredMatch = catalogHeader.match(/all\s+(\d+)\s+rules/i);
assert.ok(declaredMatch, 'diag_catalog.zed must declare its rule count');
const declaredCatalogCount = Number(declaredMatch[1]);
assert.equal(
  catalogCount,
  declaredCatalogCount,
  `diag catalog shard count (${catalogCount}) disagrees with diag_catalog.zed header (${declaredCatalogCount})`,
);

function findStaleDeclaredDiagCounts(txt, expectedCount) {
  const stale = [];
  const declaredRe = /\b(\d{3,4})\s+(?:offline\s+)?(?:diagnostic|rule|cataloged)\b/gi;
  for (const m of txt.matchAll(declaredRe)) {
    const declared = Number(m[1]);
    if (declared !== expectedCount) {
      stale.push({ declared, phrase: m[0] });
    }
  }
  return stale;
}

// Self-check D3 dynamic comparator (not a hardcoded 386/387/393 denylist).
assert.equal(findStaleDeclaredDiagCounts(`Live catalog has ${catalogCount} diagnostic rules.`, catalogCount).length, 0);
assert.equal(findStaleDeclaredDiagCounts('Catalog has 393 offline diagnostic rules.', catalogCount).length, 1);
assert.equal(findStaleDeclaredDiagCounts('Catalog has 399 diagnostic rules and 405 cataloged items.', catalogCount).length, 2);

const mdFiles = await walkMd(designRoot);
assert.ok(mdFiles.length >= 44, `expected >= 44 design markdown files, got ${mdFiles.length}`);

const failures = [];
for (const f of mdFiles) {
  const rel = path.relative(repoRoot, f).split(path.sep).join('/');
  const txt = await fs.readFile(f, 'utf8');
  const loc = txt.split('\n').length - (txt.endsWith('\n') ? 1 : 0);
  if (rel !== 'design/ZED_AUTHORING_PROMPT.md' && loc > 500) {
    failures.push(`${rel} exceeds 500 LOC (${loc})`);
  }
  for (const hit of findStaleDeclaredDiagCounts(txt, catalogCount)) {
    failures.push(
      `${rel} declares stale diagnostic count "${hit.phrase}" (${hit.declared} != live catalog ${catalogCount})`,
    );
  }
}

assert.equal(failures.length, 0, `Design hygiene failures:\n${failures.join('\n')}`);
console.log(`DESIGN_HYGIENE_OK (files=${mdFiles.length}, diag_rules=${catalogCount})`);
