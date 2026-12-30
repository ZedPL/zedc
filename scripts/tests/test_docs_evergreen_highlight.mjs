// Automated evergreen docs & <b>/<i> Zed code-example syntax-highlight verifier.
//
// Sweeps `README.md` and `docs/**/*.md` (explicitly excluding historical
// `docs/RELEASE_NOTES_*.md` snapshots and never touching `CHANGELOG.md`,
// `CLAUDE_AUDIT.md`, or `CODEX_AUDIT.md`) to enforce:
//   1. Evergreen version-free documentation: no stale inline Zed release version
//      numbers (`v0.x.y`, `Zed v0.9.1`, `since v0.9.0`, `pre-v0.9.1`, etc.) while
//      permitting non-release protocol/schema/ISA tokens (`ZABI v1`, `zedc.*.v1`,
//      x86-64 tiers `v2+`/`v3+`/`v4+`, `v*` tag globs, `MCP 2024-11-05`, etc.).
//   2. No raw unhighlighted ```zed fenced code blocks in `README.md` or `docs/**/*.md`.
//   3. All `<pre><code>...</code></pre>` Zed code examples follow `README.md`
//      highlighting conventions:
//        - Balanced, properly nested `<b>` and `<i>` tags only (no raw `<`, `>`, `&`).
//        - Comments (`//`, `///`, `//!`) wrapped in `<i>...</i>`.
//        - Attributes (`@sentinel`, `@cryptosafe`, `@unboxed`, `@foreign`, `@borrowed`, ...)
//          wrapped in `<b><i>@attr</i></b>`.
//        - Atoms (`#empty`, `#outOfBounds`, `#divByZero`, ...) wrapped in `<b>#atom</b>`.
//        - Zed keywords and core builtin types wrapped in `<b>...</b>`.
//   4. Self-testing negative controls proving every check fails closed.

import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, '../..');

const ZED_KEYWORDS_AND_TYPES = [
  // Control & declaration keywords
  'type', 'struct', 'import', 'if', 'then', 'else', 'match',
  'loop', 'initial', 'while', 'for', 'in', 'not', 'div', 'mod',
  'with', 'without', 'units', 'taint', 'endian', 'commutes',
  'grammar', 'test', 'this', 'true', 'false',
  // Primitive & core builtin types highlighted in README.md / ZED_STYLE_GUIDE.md
  'int', 'f64', 'f32', 'bool', 'u8', 'u16', 'u32', 'u64', 'i8', 'i16', 'i32', 'i64',
  'Utf8String', 'Bytes', 'MainArgs', 'Map', 'IntervalSet',
];

const STALE_VERSION_PATTERNS = [
  {
    name: 'inline_zed_semver',
    re: /\bv0\.\d+(?:\.\d+)*\+?\b/g,
  },
  {
    name: 'prefixed_zed_version',
    re: /\b(?:Zed|zedc|zedc-cross|zedi|zedsh|zedpl)\s+v\d+(?:\.\d+)*\+?\b/gi,
  },
  {
    name: 'temporal_version_phrase',
    re: /\b(?:since|as of|starting in|new in|added in|introduced in|removed in|deprecated in|planned for)\s+v\d+(?:\.\d+)*\+?\b/gi,
  },
  {
    name: 'pre_version_tag',
    re: /\bpre-v\d+(?:\.\d+)*\b/gi,
  },
];

async function collectMarkdownFiles(dir, relPrefix = '') {
  const out = [];
  const entries = await fs.readdir(dir, { withFileTypes: true });
  entries.sort((a, b) => a.name.localeCompare(b.name));
  for (const ent of entries) {
    const abs = path.join(dir, ent.name);
    const rel = relPrefix ? `${relPrefix}/${ent.name}` : ent.name;
    if (ent.isDirectory()) {
      out.push(...(await collectMarkdownFiles(abs, rel)));
    } else if (ent.isFile() && ent.name.endsWith('.md')) {
      out.push({ abs, rel });
    }
  }
  return out;
}

function isReleaseNotesFile(relPath) {
  return /^docs\/RELEASE_NOTES_.*\.md$/.test(relPath)
    || /^docs\/v\d+_features\/RELEASE_NOTES_.*\.md$/.test(relPath);
}

function isHistoricalAuditFile(relPath) {
  return /^docs\/v\d+_audits\/.*\.md$/.test(relPath);
}

/**
 * Checks an evergreen markdown document for stale inline version numbers.
 * Returns an array of human-readable violation strings.
 */
export function checkEvergreenVersions(relPath, content) {
  const violations = [];
  const lines = content.split(/\r?\n/);
  for (let i = 0; i < lines.length; i += 1) {
    const line = lines[i];
    for (const { name, re } of STALE_VERSION_PATTERNS) {
      re.lastIndex = 0;
      let m;
      while ((m = re.exec(line)) !== null) {
        violations.push(`${relPath}:${i + 1}: stale version reference (${name}): ${JSON.stringify(m[0])}`);
      }
    }
  }
  return violations;
}

/**
 * Checks a markdown document for raw ```zed fenced code blocks (which GitHub
 * does not natively syntax-highlight and must instead use `<pre><code>` with
 * `<b>`/`<i>` markup matching README.md).
 */
export function checkNoRawZedFences(relPath, content) {
  const violations = [];
  const lines = content.split(/\r?\n/);
  for (let i = 0; i < lines.length; i += 1) {
    if (/^\s*```+\s*zed\b/i.test(lines[i])) {
      violations.push(`${relPath}:${i + 1}: raw \`\`\`zed fence found; use <pre><code> with <b>/<i> highlighting`);
    }
  }
  return violations;
}

/**
 * Validates balanced, properly nested `<b>` and `<i>` tags inside a `<pre><code>` body.
 */
function checkTagBalanceAndEscaping(relPath, blockLine, body) {
  const violations = [];
  const tagRe = /<(\/?)([a-zA-Z][a-zA-Z0-9]*)\b[^>]*>/g;
  const stack = [];
  let m;
  while ((m = tagRe.exec(body)) !== null) {
    const isClose = m[1] === '/';
    const tag = m[2];
    const full = m[0];
    if (tag !== 'b' && tag !== 'i') {
      violations.push(`${relPath}:${blockLine}: disallowed HTML tag inside <pre><code>: ${full}`);
      continue;
    }
    if (full !== `<${isClose ? '/' : ''}${tag}>`) {
      violations.push(`${relPath}:${blockLine}: HTML tag must not carry attributes: ${full}`);
      continue;
    }
    if (!isClose) {
      stack.push(tag);
    } else {
      const top = stack.pop();
      if (top !== tag) {
        violations.push(`${relPath}:${blockLine}: mismatched closing tag </${tag}> (expected ${top ? `</${top}>` : 'none'})`);
      }
    }
  }
  if (stack.length > 0) {
    violations.push(`${relPath}:${blockLine}: unclosed HTML tag(s) inside <pre><code>: ${stack.join(', ')}`);
  }

  // Reversed <i><b>@attr</b></i> violates README.md's <b><i>@attr</i></b> convention.
  const reversedAttr = body.match(/<i><b>@[A-Za-z_][A-Za-z0-9_]*<\/b><\/i>/g);
  if (reversedAttr) {
    violations.push(`${relPath}:${blockLine}: attribute uses <i><b>@attr</b></i> instead of <b><i>@attr</i></b>: ${reversedAttr.join(', ')}`);
  }

  // After stripping valid <b>/<i> tags, no raw <, >, or unescaped & may remain.
  const stripped = body.replace(/<\/?(?:b|i)>/g, '');
  if (stripped.includes('<')) {
    violations.push(`${relPath}:${blockLine}: unescaped '<' inside <pre><code> (use &lt;)`);
  }
  if (stripped.includes('>')) {
    violations.push(`${relPath}:${blockLine}: unescaped '>' inside <pre><code> (use &gt;)`);
  }
  if (/&(?!lt;|gt;|amp;|quot;|#39;)/.test(stripped)) {
    violations.push(`${relPath}:${blockLine}: unescaped '&' inside <pre><code> (use &amp;)`);
  }

  return violations;
}

/**
 * Validates every `<pre><code>...</code></pre>` block in a markdown file against
 * README.md's `<b>`/`<i>` Zed syntax-highlighting conventions.
 */
export function checkPreCodeHighlights(relPath, content) {
  const violations = [];
  const openCount = (content.match(/<pre><code>/g) || []).length;
  const closeCount = (content.match(/<\/code><\/pre>/g) || []).length;
  if (openCount !== closeCount) {
    violations.push(`${relPath}: mismatched <pre><code> (${openCount}) vs </code></pre> (${closeCount})`);
    return { blockCount: 0, violations };
  }

  const blockRe = /<pre><code>([\s\S]*?)<\/code><\/pre>/g;
  let blockCount = 0;
  let m;
  while ((m = blockRe.exec(content)) !== null) {
    blockCount += 1;
    const blockLine = content.slice(0, m.index).split('\n').length;
    const body = m[1];

    if (!/<(?:b|i)>/.test(body)) {
      violations.push(`${relPath}:${blockLine}: <pre><code> block has no <b>/<i> syntax highlighting`);
      continue;
    }

    violations.push(...checkTagBalanceAndEscaping(relPath, blockLine, body));

    // Strip <b><i>...</i></b> (attributes) and <b>...</b> (keywords/types/atoms) first,
    // then verify every standalone <i>...</i> span is a Zed comment (`//...`).
    const withoutBold = body.replace(/<b>(?:<i>)?[\s\S]*?(?:<\/i>)?<\/b>/g, '');
    const italicRe = /<i>([\s\S]*?)<\/i>/g;
    let im;
    while ((im = italicRe.exec(withoutBold)) !== null) {
      if (!im[1].trimStart().startsWith('//')) {
        violations.push(`${relPath}:${blockLine}: standalone <i>...</i> must only wrap comments (got ${JSON.stringify(im[1].slice(0, 40))})`);
      }
    }
    const withoutComments = withoutBold.replace(/<i>[\s\S]*?<\/i>/g, '');
    const withoutStrings = withoutComments.replace(/"(?:\\.|[^"\\])*"/g, '""');

    const rawComments = withoutStrings.match(/\/\/[^\n]*/g);
    if (rawComments) {
      violations.push(`${relPath}:${blockLine}: unhighlighted comment(s) (wrap in <i>...</i>): ${rawComments[0]}`);
    }

    const rawAttrs = withoutStrings.match(/@[A-Za-z_][A-Za-z0-9_]*/g);
    if (rawAttrs) {
      violations.push(`${relPath}:${blockLine}: unhighlighted attribute(s) (wrap in <b><i>@...</i></b>): ${[...new Set(rawAttrs)].join(', ')}`);
    }

    const rawAtoms = withoutStrings.match(/#[A-Za-z_][A-Za-z0-9_]*/g);
    if (rawAtoms) {
      violations.push(`${relPath}:${blockLine}: unhighlighted atom(s) (wrap in <b>#...</b>): ${[...new Set(rawAtoms)].join(', ')}`);
    }

    for (const kw of ZED_KEYWORDS_AND_TYPES) {
      const kwRe = new RegExp(`(?<![A-Za-z0-9_.#@-])${kw}(?![A-Za-z0-9_])`, 'g');
      if (kwRe.test(withoutStrings)) {
        violations.push(`${relPath}:${blockLine}: unhighlighted Zed keyword/type '${kw}' (wrap in <b>${kw}</b>)`);
      }
    }
  }

  return { blockCount, violations };
}

// ============================================================================
// 1. Self-testing negative & positive unit tests for the verifier
// ============================================================================
{
  // Evergreen version checks: reject stale release versions
  assert.ok(checkEvergreenVersions('mock.md', 'New in v0.9.1: fast builds').length >= 1);
  assert.ok(checkEvergreenVersions('mock.md', 'Zed v0.9.0 supports X').length >= 1);
  assert.ok(checkEvergreenVersions('mock.md', 'Run pre-v0.9.1 checks').length >= 1);
  assert.ok(checkEvergreenVersions('mock.md', 'Available since v1.2.0').length >= 1);

  // Evergreen version checks: allow legitimate protocol/schema/ISA/glob tokens
  assert.deepEqual(
    checkEvergreenVersions(
      'mock.md',
      'Uses ZABI v1, schema zedc.error.v1, x86-64 v3+ / v4+, MCP 2024-11-05, real v* tags, ubuntu-24.04-arm.',
    ),
    [],
  );

  // Raw ```zed fence check
  assert.ok(checkNoRawZedFences('mock.md', '```zed\nmain() -> int = 0;\n```\n').length === 1);
  assert.deepEqual(checkNoRawZedFences('mock.md', 'Inline ```` ```zed ```` mention is fine.\n'), []);

  // Valid README-style highlighted snippet passes cleanly
  const validSnippet = [
    '<pre><code><i>// Comment with &lt;angle&gt; &amp; ok</i>',
    '<b><i>@cryptosafe</i></b>',
    'f(x: <b>int</b>) -&gt; <b>int</b> | <b>#empty</b> = <b>if</b> x &lt; 0 <b>then</b> <b>#empty</b> <b>else</b> x;',
    '</code></pre>',
  ].join('\n');
  assert.deepEqual(checkPreCodeHighlights('mock.md', validSnippet).violations, []);

  // Negative controls for <pre><code> highlighting
  assert.ok(checkPreCodeHighlights('mock.md', '<pre><code>x = 1 < 2; <b>int</b></code></pre>').violations.some((v) => v.includes("unescaped '<'")));
  assert.ok(checkPreCodeHighlights('mock.md', '<pre><code><b><i>@sentinel</b></i> 0</code></pre>').violations.some((v) => v.includes('mismatched closing tag')));
  assert.ok(checkPreCodeHighlights('mock.md', '<pre><code><i><b>@sentinel</b></i> 0</code></pre>').violations.some((v) => v.includes('<i><b>@attr</b></i>')));
  assert.ok(checkPreCodeHighlights('mock.md', '<pre><code><i>@sentinel</i> <b>int</b></code></pre>').violations.some((v) => v.includes('standalone <i>...</i>')));
  assert.ok(checkPreCodeHighlights('mock.md', '<pre><code>x <b>else</b> #empty -&gt; @sentinel 0</code></pre>').violations.some((v) => v.includes('unhighlighted attribute')));
  assert.ok(checkPreCodeHighlights('mock.md', '<pre><code>x <b>else</b> #empty -&gt; <b><i>@sentinel</i></b> 0</code></pre>').violations.some((v) => v.includes('unhighlighted atom')));
  assert.ok(checkPreCodeHighlights('mock.md', '<pre><code>// raw comment\n<b>int</b></code></pre>').violations.some((v) => v.includes('unhighlighted comment')));
  assert.ok(checkPreCodeHighlights('mock.md', '<pre><code><b>f32</b> <b>with</b> commutes(<b>#all</b>)</code></pre>').violations.some((v) => v.includes("'commutes'")));
  assert.ok(checkPreCodeHighlights('mock.md', '<pre><code>plain_unhighlighted = 42;</code></pre>').violations.some((v) => v.includes('no <b>/<i>')));
}

// ============================================================================
// 2. Live sweep over README.md and docs/**/*.md
// ============================================================================
const docsFiles = await collectMarkdownFiles(path.join(repoRoot, 'docs'), 'docs');
const allTargets = [{ abs: path.join(repoRoot, 'README.md'), rel: 'README.md' }, ...docsFiles];

const requiredEvergreenDocs = [
  'README.md',
  'docs/README.md',
  'docs/BOOTSTRAPPING.md',
  'docs/CLI_REFERENCE.md',
  'docs/RELEASE_DISTRIBUTION_SETUP.md',
  'docs/TWO_AXIS_COMPILER_SPECIALIZATION.md',
  'docs/ZED_STYLE_GUIDE.md',
  'docs/ZERO_ALIAS_BEYOND_PERCEUS_SPEC.md',
];
const discoveredRelSet = new Set(allTargets.map((f) => f.rel));
for (const req of requiredEvergreenDocs) {
  assert.ok(discoveredRelSet.has(req), `expected documentation file missing: ${req}`);
}

const allViolations = [];
let evergreenCount = 0;
let releaseNotesSkipped = 0;
let totalPreCodeBlocks = 0;

for (const { abs, rel } of allTargets) {
  if (isHistoricalAuditFile(rel)) {
    releaseNotesSkipped += 1;
    continue;
  }
  const content = await fs.readFile(abs, 'utf8');

  if (isReleaseNotesFile(rel)) {
    releaseNotesSkipped += 1;
  } else {
    evergreenCount += 1;
    allViolations.push(...checkEvergreenVersions(rel, content));
  }

  allViolations.push(...checkNoRawZedFences(rel, content));

  const { blockCount, violations } = checkPreCodeHighlights(rel, content);
  totalPreCodeBlocks += blockCount;
  allViolations.push(...violations);
}

assert.ok(evergreenCount >= requiredEvergreenDocs.length, `expected >= ${requiredEvergreenDocs.length} evergreen docs, saw ${evergreenCount}`);
assert.ok(totalPreCodeBlocks >= 20, `expected >= 20 highlighted <pre><code> blocks across docs, saw ${totalPreCodeBlocks}`);
assert.deepEqual(
  allViolations,
  [],
  `Docs evergreen/highlight violations found:\n${allViolations.join('\n')}`,
);

console.log(
  `DOCS_EVERGREEN_HIGHLIGHT_TESTS_OK (evergreen_files=${evergreenCount}, release_notes_excluded=${releaseNotesSkipped}, pre_code_blocks=${totalPreCodeBlocks})`,
);
