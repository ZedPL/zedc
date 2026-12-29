// Strict RED->GREEN regression test for CLAUDE_AUDIT W60 and W61:
// - W60: design/ZED_AUTHORING_PROMPT.md §6 core carriers & methods line must not list
//   removed `.fold` on arrays, must write `.isEmpty()` (not property `.isEmpty`), and
//   must write `.pop()` with return type `([T], T) | #empty`.
// - W61: scripts/build_api_docs.sh `tok_re` must not turn index expressions after `'`, `"`,
//   `}`, `?`, `;` (HTML entities), or non-ASCII Unicode letters (e.g. `café[i]`) into links,
//   while still linking genuine intra-doc `[symbol]` references.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, '..', '..', '..');

// --- W60: design/ZED_AUTHORING_PROMPT.md §6 core carriers & methods ---
const promptPath = path.join(repoRoot, 'design', 'ZED_AUTHORING_PROMPT.md');
const promptText = await fs.readFile(promptPath, 'utf8');
const carriersLine = promptText
  .split('\n')
  .find((ln) => ln.startsWith('- **Core carriers & methods:**'));
assert.ok(carriersLine, 'W60: missing "- **Core carriers & methods:**" line in ZED_AUTHORING_PROMPT.md');

assert.equal(
  carriersLine.includes('`.fold`'),
  false,
  `W60: ZED_AUTHORING_PROMPT.md must drop unsupported \`.fold\` on arrays:\n${carriersLine}`,
);
assert.ok(
  carriersLine.includes('`.foldl`'),
  'W60: ZED_AUTHORING_PROMPT.md must retain `.foldl` on arrays',
);
assert.equal(
  carriersLine.includes('`.isEmpty`'),
  false,
  `W60: ZED_AUTHORING_PROMPT.md must write \`.isEmpty()\` instead of property \`.isEmpty\`:\n${carriersLine}`,
);
assert.ok(
  carriersLine.includes('`.isEmpty()`'),
  'W60: ZED_AUTHORING_PROMPT.md must document `.isEmpty()` on Utf8String',
);
assert.equal(
  carriersLine.includes('`.pop`'),
  false,
  `W60: ZED_AUTHORING_PROMPT.md must write \`.pop()\` instead of property \`.pop\`:\n${carriersLine}`,
);
assert.ok(
  carriersLine.includes('`.pop()`') && carriersLine.includes('`([T], T) | #empty`'),
  'W60: ZED_AUTHORING_PROMPT.md must document `.pop()` returning `([T], T) | #empty`',
);

// --- W61: scripts/build_api_docs.sh `tokRe` index-expression protection (Zero-Python) ---
const buildApiPath = path.join(repoRoot, 'scripts', 'build_api_docs.sh');
const buildApiSrc = await fs.readFile(buildApiPath, 'utf8');
const tokMatch = buildApiSrc.match(/const\s+tokRe\s*=\s*\/((?:\\\/|[^/\n])+)\/([a-z]+);/);
assert.ok(tokMatch, 'W61: could not locate Node.js tokRe definition in scripts/build_api_docs.sh');

const tokRe = new RegExp(tokMatch[1], tokMatch[2]);
assert.ok(tokMatch[2].includes('u'), 'W61: tokRe must enable Unicode /u flag for non-ASCII identifiers');

function matchedSyms(text) {
  const out = [];
  for (const m of text.matchAll(tokRe)) {
    if (m[2]) out.push(m[2]);
  }
  return out;
}

// Negative controls: NONE of these index expressions may be rewritten into links.
const negCases = [
  '"abc"[i]',
  "xs'[i]",
  '{ a }[i]',
  'café[i]',
  'αβ[i]',
  '&quot;abc&quot;[i]',
  'xs&#39;[i]',
  'm?[i]',
  'xs[i]',
  'xs[i][i]',
  'f()[i]',
  '`[i]`',
];
const badNeg = {};
for (const c of negCases) {
  const hits = matchedSyms(c);
  if (hits.length > 0) badNeg[c] = hits;
}

// Positive controls: genuine intra-doc links MUST still match.
const posCases = {
  'See [Foo] for details.': ['Foo'],
  '<p>[Bar]</p>': ['Bar'],
  'Takes ([Baz]) and [Qux].': ['Baz', 'Qux'],
  '[mod.sym]': ['mod.sym'],
};
const badPos = {};
for (const [c, exp] of Object.entries(posCases)) {
  const got = matchedSyms(c);
  if (JSON.stringify(got) !== JSON.stringify(exp)) badPos[c] = [got, exp];
}

assert.deepEqual(
  badNeg,
  {},
  `W61: tokRe falsely matched index expressions as doc links: ${JSON.stringify(badNeg)}`,
);
assert.deepEqual(
  badPos,
  {},
  `W61: tokRe broke genuine intra-doc links: ${JSON.stringify(badPos)}`,
);

console.log('W60_W61_PROMPT_AND_API_DOCS_OK');
