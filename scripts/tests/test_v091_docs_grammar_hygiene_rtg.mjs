// Automated pre-v0.9.1 evergreen docs & grammar hygiene RTG verifier.
//
// Sweeps `README.md` and `design/**/*.md` (excluding `CLAUDE_AUDIT.md`,
// `CODEX_AUDIT.md`, `CHANGELOG*`, and `RELEASE*`) to enforce:
//   1. Mandatory `.acc` / `.acc'` dotted loop field references on `initial .acc`
//      loop fields (`E_SYN_UNDOTTED_FIELD_REF`).
//   2. Strict semicolon hygiene on non-bound `if` / `for` statements — forbidden
//      trailing `;` (`E_SYN_EMPTY_STMT`) and zero stray empty `;` / `;;`, while
//      preserving mandatory `;` on bound/expression `if` / `for`.
//   3. Zero inline Zed release version numbers in evergreen docs (`v0.x.y`,
//      `Zed v...`, `since v...`, `pre-v...`, bare `0.9.x`/`0.8.x`/`0.7.x`),
//      while permitting external protocol/schema/ISA tokens (`ZABI v1`,
//      `OCP MX v1.0`, `DLPack v1.0`, `x86-64 v3+`, IP addresses, `v*` globs).
//   4. `<b>`/`<i>` Zed code-example syntax highlighting across every
//      `<pre><code>...</code></pre>` block and zero raw ```zed fenced blocks.
//   5. Self-testing positive & negative controls proving every check fails closed.

import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, '../..');

const ZED_KEYWORDS_AND_TYPES = [
  'type', 'struct', 'import', 'if', 'then', 'else', 'match', 'loop', 'initial',
  'while', 'until', 'for', 'in', 'where', 'return', 'break', 'as', 'into', 'not',
  'div', 'mod', 'with', 'without', 'units', 'taint', 'endian', 'commutes',
  'grammar', 'test', 'this', 'true', 'false', 'int', 'f64', 'f32', 'f16', 'f4',
  'rat', 'bool', 'u8', 'u16', 'u32', 'u64', 'i8', 'i16', 'i32', 'i64',
  'Utf8String', 'Bytes', 'MainArgs', 'Map', 'Stream', 'IntervalSet',
];

const STALE_VERSION_PATTERNS = [
  { name: 'inline_zed_semver', re: /\bv0\.\d+(?:\.\d+)*\+?\b/g },
  { name: 'bare_zed_semver', re: /(?<![0-9.])0\.[789]\.\d+\b/g },
  { name: 'prefixed_zed_version', re: /\b(?:Zed|zedc|zedc-cross|zedi|zedsh|zedpl)\s+v\d+(?:\.\d+)*\+?\b/gi },
  { name: 'temporal_version_phrase', re: /\b(?:since|as of|starting in|new in|added in|introduced in|removed in|deprecated in|planned for)\s+v\d+(?:\.\d+)*\+?\b/gi },
  { name: 'pre_version_tag', re: /\bpre-v\d+(?:\.\d+)*\b/gi },
];

export function isExcludedDoc(relPath) {
  const base = path.basename(relPath);
  return (
    base === 'CLAUDE_AUDIT.md' ||
    base === 'CODEX_AUDIT.md' ||
    /^CHANGELOG/i.test(base) ||
    /^RELEASE/i.test(base)
  );
}

async function collectMarkdownFiles(dir, relPrefix = '') {
  const out = [];
  const entries = await fs.readdir(dir, { withFileTypes: true });
  entries.sort((a, b) => a.name.localeCompare(b.name));
  for (const ent of entries) {
    const abs = path.join(dir, ent.name);
    const rel = relPrefix ? `${relPrefix}/${ent.name}` : ent.name;
    if (ent.isDirectory()) {
      out.push(...(await collectMarkdownFiles(abs, rel)));
    } else if (ent.isFile() && ent.name.endsWith('.md') && !isExcludedDoc(rel)) {
      out.push({ abs, rel });
    }
  }
  return out;
}

function stripTagsToPlainZed(body) {
  return body
    .replace(/<\/?(?:b|i)>/g, '')
    .replace(/&lt;/g, '<')
    .replace(/&gt;/g, '>')
    .replace(/&amp;/g, '&')
    .replace(/&quot;/g, '"')
    .replace(/&#39;/g, "'");
}

function isNegativeExampleLine(line) {
  return (
    line.includes('✗') ||
    line.includes('REJECTED') ||
    line.includes('E_SYN_EMPTY_STMT') ||
    line.includes('E_SYN_UNDOTTED_FIELD_REF')
  );
}

function isNegativeExampleBlock(plain) {
  const firstLine = plain.trimStart().split(/\r?\n/, 1)[0] || '';
  return /^\/\/\s*✗/.test(firstLine);
}

function stripCommentsAndStringsPreserveLines(src) {
  let out = '';
  for (let i = 0; i < src.length;) {
    if (src[i] === '/' && src[i + 1] === '/') {
      while (i < src.length && src[i] !== '\n') i += 1;
      continue;
    }
    if (src[i] === '"') {
      out += '""';
      i += 1;
      while (i < src.length) {
        if (src[i] === '\\' && i + 1 < src.length) i += 2;
        else if (src[i] === '"') { i += 1; break; }
        else { if (src[i] === '\n') out += '\n'; i += 1; }
      }
      continue;
    }
    out += src[i++];
  }
  return out;
}

function findLoopBodies(code) {
  const bodies = [];
  const loopRe = /\bloop\b(?:\s+[A-Za-z_][A-Za-z0-9_]*)?\s*\{/g;
  let m;
  while ((m = loopRe.exec(code)) !== null) {
    const openIdx = code.indexOf('{', m.index);
    let depth = 0;
    let endIdx = -1;
    for (let i = openIdx; i < code.length; i += 1) {
      if (code[i] === '{') depth += 1;
      else if (code[i] === '}' && --depth === 0) { endIdx = i; break; }
    }
    if (endIdx !== -1) {
      bodies.push({
        body: code.slice(openIdx + 1, endIdx),
        startLineOffset: code.slice(0, openIdx).split('\n').length - 1,
      });
    }
  }
  return bodies;
}

/** Check 1: Mandatory `.acc` / `.acc'` dotted loop field references on `initial .acc`. */
export function checkDottedLoopFieldRefs(relPath, content) {
  const violations = [];
  const blockRe = /<pre><code>([\s\S]*?)<\/code><\/pre>/g;
  let m;
  while ((m = blockRe.exec(content)) !== null) {
    const blockLine = content.slice(0, m.index).split('\n').length;
    const plain = stripTagsToPlainZed(m[1]);
    if (isNegativeExampleBlock(plain)) continue;
    const masked = plain.split(/\r?\n/).map((l) => (isNegativeExampleLine(l) ? '' : l)).join('\n');
    const code = stripCommentsAndStringsPreserveLines(masked);

    for (const { body, startLineOffset } of findLoopBodies(code)) {
      const lines = body.split('\n');
      const dottedFields = new Set();
      for (const line of lines) {
        if (!/\binitial\b/.test(line)) continue;
        const lhs = line.split('=')[0];
        const fieldRe = /(?<![A-Za-z0-9_])\.([A-Za-z_][A-Za-z0-9_]*)/g;
        let fm;
        while ((fm = fieldRe.exec(lhs)) !== null) dottedFields.add(fm[1]);
      }
      if (dottedFields.size === 0) continue;

      for (let idx = 0; idx < lines.length; idx += 1) {
        const line = lines[idx];
        const absLine = blockLine + startLineOffset + idx;
        for (const field of dottedFields) {
          const writeRe = new RegExp(`(?<![.A-Za-z0-9_])${field}(?:'|\\*\\.)`, 'g');
          if (writeRe.test(line)) {
            violations.push(`${relPath}:${absLine}: undotted write/mutating call on \`initial .${field}\` loop field`);
            continue;
          }
          const checkTarget = /\binitial\b/.test(line) ? line.slice(line.indexOf('=') + 1) : line;
          const readRe = new RegExp(`(?<![.A-Za-z0-9_#@])${field}(?![A-Za-z0-9_']|\\s*:(?!:))`, 'g');
          if (readRe.test(checkTarget)) {
            violations.push(`${relPath}:${absLine}: undotted read of \`initial .${field}\` loop field`);
          }
        }
      }
    }
  }
  return violations;
}

/** Check 2: Strict `;` hygiene on non-bound `if` / `for` statements & stray `;`. */
export function checkIfForSemicolonHygiene(relPath, content) {
  const violations = [];
  const blockRe = /<pre><code>([\s\S]*?)<\/code><\/pre>/g;
  const inlineSemiRe = /(?:^|[;{])\s*(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s+)?(?:if|for)\b[^{};=]*\{[^{}]*\}(?:\s*else(?:\s+if\b[^{};=]*)?\s*\{[^{}]*\})*\s*;/;
  let m;
  while ((m = blockRe.exec(content)) !== null) {
    const blockLine = content.slice(0, m.index).split('\n').length;
    const plain = stripTagsToPlainZed(m[1]);
    if (isNegativeExampleBlock(plain)) continue;
    const masked = plain.split(/\r?\n/).map((l) => (isNegativeExampleLine(l) ? '' : l)).join('\n');
    const codeLines = stripCommentsAndStringsPreserveLines(masked).split('\n');

    for (let idx = 0; idx < codeLines.length; idx += 1) {
      const line = codeLines[idx];
      const absLine = blockLine + idx;
      if (/;;/.test(line)) violations.push(`${relPath}:${absLine}: double semicolon \`;;\` (E_SYN_EMPTY_STMT)`);
      if (/\{\s*;/.test(line)) violations.push(`${relPath}:${absLine}: stray empty \`;\` after \`{\` (E_SYN_EMPTY_STMT)`);

      const trimmed = line.trim();
      const prevTrimmed = idx > 0 ? codeLines[idx - 1].trim() : '';
      const isBindCont = prevTrimmed.endsWith('=');
      if (
        !isBindCont &&
        ((/^(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s+)?(?:if|for)\b/.test(trimmed) && /\}\s*;\s*$/.test(trimmed)) ||
          inlineSemiRe.test(trimmed))
      ) {
        violations.push(`${relPath}:${absLine}: forbidden trailing \`;\` after non-bound \`if\`/\`for\` (E_SYN_EMPTY_STMT)`);
      }

      const openMatch = line.match(/^(\s*)(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?\s+)?(if|for)\b/);
      if (!isBindCont && openMatch && line.includes('{') && !trimmed.endsWith('}') && !trimmed.endsWith('};')) {
        const indent = openMatch[1];
        const closeSemiRe = new RegExp(`^${indent}\\}\\s*;\\s*$`);
        const closePlainRe = new RegExp(`^${indent}\\}\\s*$`);
        for (let j = idx + 1; j < codeLines.length; j += 1) {
          if (closeSemiRe.test(codeLines[j])) {
            violations.push(`${relPath}:${blockLine + j}: forbidden trailing \`;\` after non-bound \`${openMatch[2]}\` block (E_SYN_EMPTY_STMT)`);
            break;
          }
          if (closePlainRe.test(codeLines[j])) break;
        }
      }
    }
  }
  return violations;
}

/** Check 3: Evergreen version-free documentation. */
export function checkEvergreenVersions(relPath, content) {
  const violations = [];
  const lines = content.split(/\r?\n/);
  for (let i = 0; i < lines.length; i += 1) {
    for (const { name, re } of STALE_VERSION_PATTERNS) {
      re.lastIndex = 0;
      let m;
      while ((m = re.exec(lines[i])) !== null) {
        violations.push(`${relPath}:${i + 1}: stale version reference (${name}): ${JSON.stringify(m[0])}`);
      }
    }
  }
  return violations;
}

/** Check 4a: Zero raw ```zed fenced code blocks. */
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
    if (!isClose) stack.push(tag);
    else {
      const top = stack.pop();
      if (top !== tag) {
        violations.push(`${relPath}:${blockLine}: mismatched closing tag </${tag}> (expected ${top ? `</${top}>` : 'none'})`);
      }
    }
  }
  if (stack.length > 0) violations.push(`${relPath}:${blockLine}: unclosed HTML tag(s): ${stack.join(', ')}`);
  const reversedAttr = body.match(/<i><b>@[A-Za-z_][A-Za-z0-9_]*<\/b><\/i>/g);
  if (reversedAttr) violations.push(`${relPath}:${blockLine}: reversed <i><b>@attr</b></i>: ${reversedAttr.join(', ')}`);

  const stripped = body.replace(/<\/?(?:b|i)>/g, '');
  if (stripped.includes('<')) violations.push(`${relPath}:${blockLine}: unescaped '<' inside <pre><code>`);
  if (stripped.includes('>')) violations.push(`${relPath}:${blockLine}: unescaped '>' inside <pre><code>`);
  if (/&(?!lt;|gt;|amp;|quot;|#39;)/.test(stripped)) {
    violations.push(`${relPath}:${blockLine}: unescaped '&' inside <pre><code>`);
  }
  return violations;
}

/** Check 4b: Every `<pre><code>...</code></pre>` block uses README-style `<b>`/`<i>` highlighting. */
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

    const withoutBold = body.replace(/<b>(?:<i>)?[\s\S]*?(?:<\/i>)?<\/b>/g, '');
    const italicRe = /<i>([\s\S]*?)<\/i>/g;
    let im;
    while ((im = italicRe.exec(withoutBold)) !== null) {
      if (!im[1].trimStart().startsWith('//')) {
        violations.push(`${relPath}:${blockLine}: standalone <i>...</i> must only wrap comments`);
      }
    }
    const withoutStrings = withoutBold.replace(/<i>[\s\S]*?<\/i>/g, '').replace(/"(?:\\.|[^"\\])*"/g, '""');

    const rawComments = withoutStrings.match(/\/\/[^\n]*/g);
    if (rawComments) violations.push(`${relPath}:${blockLine}: unhighlighted comment(s): ${rawComments[0]}`);
    const rawAttrs = withoutStrings.match(/@[A-Za-z_][A-Za-z0-9_]*/g);
    if (rawAttrs) violations.push(`${relPath}:${blockLine}: unhighlighted attribute(s): ${[...new Set(rawAttrs)].join(', ')}`);
    const rawAtoms = withoutStrings.match(/#[A-Za-z_][A-Za-z0-9_]*/g);
    if (rawAtoms) violations.push(`${relPath}:${blockLine}: unhighlighted atom(s): ${[...new Set(rawAtoms)].join(', ')}`);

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
// 1. Self-testing positive & negative controls (fail-closed proof)
// ============================================================================
{
  const goodLoop = [
    '<pre><code>r = <b>loop</b> i {',
    '    <b>initial</b> .acc = 0;',
    '    <b>while</b> .acc &lt; 10;',
    "    <b>if</b> i <b>mod</b> 2 == 0 { .acc' = .acc + i; }",
    '}; r.acc</code></pre>',
  ].join('\n');
  assert.deepEqual(checkDottedLoopFieldRefs('mock.md', goodLoop), []);
  assert.deepEqual(
    checkDottedLoopFieldRefs('mock.md', "<pre><code>x = <b>loop</b> i { <b>initial</b> acc = 0; <b>while</b> acc &lt; 5; acc' = acc + i; acc' };</code></pre>"),
    [],
  );
  assert.ok(checkDottedLoopFieldRefs('mock.md', "<pre><code><b>loop</b> i { <b>initial</b> .acc = 0; <b>while</b> i &lt; 3; acc' = .acc + 1; }</code></pre>").length >= 1);
  assert.ok(checkDottedLoopFieldRefs('mock.md', "<pre><code><b>loop</b> i { <b>initial</b> .acc = 0; <b>while</b> acc &lt; 3; .acc' = acc + 1; }</code></pre>").length >= 1);
  assert.ok(checkDottedLoopFieldRefs('mock.md', '<pre><code><b>loop</b> i { <b>initial</b> .out = []; <b>while</b> i &lt; 3; out*.push(i); }</code></pre>').length >= 1);

  const goodIfFor = [
    '<pre><code>f(c: <b>bool</b>, xs: [<b>int</b>]) -&gt; <b>int</b> {',
    '    <b>if</b> c { g(); }',
    '    <b>for</b> x <b>in</b> xs { h(x); }',
    '    v = <b>if</b> c { 1 } <b>else</b> { 2 };',
    '    ys = <b>for</b> x <b>in</b> xs { x + 1 };',
    '    v + ys.len',
    '}</code></pre>',
  ].join('\n');
  assert.deepEqual(checkIfForSemicolonHygiene('mock.md', goodIfFor), []);
  assert.ok(checkIfForSemicolonHygiene('mock.md', '<pre><code>f(c: <b>bool</b>) { <b>if</b> c { g(); }; }</code></pre>').length >= 1);
  assert.ok(checkIfForSemicolonHygiene('mock.md', '<pre><code>f(c: <b>bool</b>) {\n    <b>if</b> c {\n        g();\n    };\n}</code></pre>').length >= 1);
  assert.ok(checkIfForSemicolonHygiene('mock.md', '<pre><code>f(xs: [<b>int</b>]) { <b>for</b> x <b>in</b> xs { h(x); }; }</code></pre>').length >= 1);
  assert.ok(checkIfForSemicolonHygiene('mock.md', '<pre><code>f() { x = 1;; }</code></pre>').length >= 1);

  assert.ok(checkEvergreenVersions('mock.md', 'New in v0.9.1: dotted fields').length >= 1);
  assert.ok(checkEvergreenVersions('mock.md', 'Zed v0.9.0 supports X').length >= 1);
  assert.ok(checkEvergreenVersions('mock.md', 'pre-v0.9.1 check').length >= 1);
  assert.ok(checkEvergreenVersions('mock.md', 'Targets 0.9.1 release').length >= 1);
  assert.deepEqual(
    checkEvergreenVersions('mock.md', 'ZABI v1, OCP MX v1.0, DLPack v1.0, Safe Pickle v0-5, 10.0.0.12:5432, x86-64 v3+, v* tags.'),
    [],
  );

  assert.equal(checkNoRawZedFences('mock.md', '```zed\nmain() -> int = 0;\n```\n').length, 1);
  assert.deepEqual(checkNoRawZedFences('mock.md', 'Inline ```` ```zed ```` mention.\n'), []);
  assert.ok(checkPreCodeHighlights('mock.md', '<pre><code><b>f32</b> <b>with</b> commutes(<b>#all</b>);</code></pre>').violations.some((v) => v.includes("'commutes'")));
  assert.ok(checkPreCodeHighlights('mock.md', '<pre><code>ok = a &amp;&amp;&amp; b;</code></pre>').violations.some((v) => v.includes('no <b>/<i>')));
  assert.equal(isExcludedDoc('CLAUDE_AUDIT.md'), true);
  assert.equal(isExcludedDoc('CODEX_AUDIT.md'), true);
  assert.equal(isExcludedDoc('CHANGELOG.md'), true);
  assert.equal(isExcludedDoc('docs/RELEASE_NOTES_v0.9.1.md'), true);
  assert.equal(isExcludedDoc('README.md'), false);
}

// ============================================================================
// 2. Live sweep over README.md and design/**/*.md
// ============================================================================
const designFiles = await collectMarkdownFiles(path.join(repoRoot, 'design'), 'design');
const allTargets = [{ abs: path.join(repoRoot, 'README.md'), rel: 'README.md' }, ...designFiles];

const requiredSpecFiles = [
  'README.md',
  'design/README.md',
  'design/ZED_AUTHORING_PROMPT.md',
  'design/02-lexical-and-syntax/02-grammar-and-surface.md',
  'design/02-lexical-and-syntax/03-canonical-formatting.md',
  'design/03-core-calculus-and-semantics/04-generations-and-recursion.md',
  'design/03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md',
];
const discoveredSet = new Set(allTargets.map((f) => f.rel));
for (const req of requiredSpecFiles) {
  assert.ok(discoveredSet.has(req), `expected evergreen doc missing: ${req}`);
}

const allViolations = [];
let totalPreCodeBlocks = 0;
for (const { abs, rel } of allTargets) {
  const content = await fs.readFile(abs, 'utf8');
  allViolations.push(...checkDottedLoopFieldRefs(rel, content));
  allViolations.push(...checkIfForSemicolonHygiene(rel, content));
  allViolations.push(...checkEvergreenVersions(rel, content));
  allViolations.push(...checkNoRawZedFences(rel, content));
  const { blockCount, violations } = checkPreCodeHighlights(rel, content);
  totalPreCodeBlocks += blockCount;
  allViolations.push(...violations);
}

assert.ok(allTargets.length >= 50, `expected >= 50 evergreen design/README docs, saw ${allTargets.length}`);
assert.ok(totalPreCodeBlocks >= 100, `expected >= 100 highlighted <pre><code> blocks, saw ${totalPreCodeBlocks}`);
assert.deepEqual(
  allViolations,
  [],
  `v0.9.1 docs grammar/hygiene violations found (${allViolations.length}):\n${allViolations.join('\n')}`,
);

console.log(
  `V091_DOCS_GRAMMAR_HYGIENE_RTG_OK (files=${allTargets.length}, pre_code_blocks=${totalPreCodeBlocks}, violations=0)`,
);
