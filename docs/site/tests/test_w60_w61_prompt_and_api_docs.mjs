// Strict RED->GREEN regression test for CLAUDE_AUDIT W60 and W61:
// - W60: design/ZED_AUTHORING_PROMPT.md §6 core carriers & methods line must not list
//   removed `.fold` on arrays, must write `.isEmpty()` (not property `.isEmpty`), and
//   must write `.pop()` with return type `([T], T) | #empty`.
// - W61: scripts/build_api_docs.sh `tok_re` must not turn index expressions after `'`, `"`,
//   `}`, `?`, `;` (HTML entities), or non-ASCII Unicode letters (e.g. `café[i]`) into links,
//   while still linking genuine intra-doc `[symbol]` references.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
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

// --- W61: scripts/build_api_docs.sh `tok_re` index-expression protection ---
const buildApiPath = path.join(repoRoot, 'scripts', 'build_api_docs.sh');
const buildApiSrc = await fs.readFile(buildApiPath, 'utf8');
const tokMatch = buildApiSrc.match(/tok_re\s*=\s*re\.compile\(\s*(r'[\s\S]*?'),\s*re\.S,\s*\)/);
assert.ok(tokMatch, 'W61: could not locate tok_re definition in scripts/build_api_docs.sh');

const pyCheck = `
import json, re, sys
pat = ${tokMatch[1]}
tok_re = re.compile(pat, re.S)

def matched_syms(text):
    return [m.group(2) for m in tok_re.finditer(text) if m.group(2)]

# Negative controls: NONE of these index expressions may be rewritten into links.
neg_cases = [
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
    '\`[i]\`',
]
bad_neg = {c: matched_syms(c) for c in neg_cases if matched_syms(c)}

# Positive controls: genuine intra-doc links MUST still match.
pos_cases = {
    'See [Foo] for details.': ['Foo'],
    '<p>[Bar]</p>': ['Bar'],
    'Takes ([Baz]) and [Qux].': ['Baz', 'Qux'],
    '[mod.sym]': ['mod.sym'],
}
bad_pos = {c: (matched_syms(c), exp) for c, exp in pos_cases.items() if matched_syms(c) != exp}

print(json.dumps({'bad_neg': bad_neg, 'bad_pos': bad_pos}))
`;

const pyOut = execFileSync('python3', ['-c', pyCheck], { encoding: 'utf8' });
const res = JSON.parse(pyOut);
assert.deepEqual(
  res.bad_neg,
  {},
  `W61: tok_re falsely matched index expressions as doc links: ${JSON.stringify(res.bad_neg)}`,
);
assert.deepEqual(
  res.bad_pos,
  {},
  `W61: tok_re broke genuine intra-doc links: ${JSON.stringify(res.bad_pos)}`,
);

console.log('W60_W61_PROMPT_AND_API_DOCS_OK');
