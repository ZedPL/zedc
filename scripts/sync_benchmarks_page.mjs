#!/usr/bin/env node
// Generates the full-suite audit table and synced benchmark methodology data in
// docs/site/benchmarks.html and docs/site/benchmarks.js from
// docs/site/benchmarks_audit_data.json (single source of truth for W58 & W59).
// Pass `--check` to verify both files are in sync without modifying them.
import fs from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, '..');
const siteRoot = path.join(repoRoot, 'docs', 'site');
const dataPath = path.join(siteRoot, 'benchmarks_audit_data.json');
const htmlPath = path.join(siteRoot, 'benchmarks.html');
const jsPath = path.join(siteRoot, 'benchmarks.js');

const checkOnly = process.argv.includes('--check');

function fmtTimesHtml(s) {
  return String(s).replace(/x$/, '&times;');
}

function renderAuditTableHtml(audit) {
  const rows = audit.metrics
    .map(
      (m) =>
        `              <tr>\n` +
        `                <td><strong>${m.label}</strong></td>\n` +
        `                <td>${fmtTimesHtml(m.median)}</td>\n` +
        `                <td>${fmtTimesHtml(m.smallest)}</td>\n` +
        `                <td>${fmtTimesHtml(m.p90)}</td>\n` +
        `                <td>${fmtTimesHtml(m.largest)}</td>\n` +
        `                <td>${m.zed_below_c} of ${m.measured}</td>\n` +
        `              </tr>`,
    )
    .join('\n');

  return [
    '        <!-- BEGIN:BENCH_AUDIT_TABLE -->',
    '        <div class="bench-scorecard-wrap">',
    '          <table id="full-suite-audit-table" class="bench-scorecard-table">',
    '            <thead>',
    '              <tr>',
    `                <th>Metric (Zed &divide; GCC <code>-O3</code> C, ${audit.sweep.complete_measurements} measured at <code>${audit.compiler_revision}</code>)</th>`,
    '                <th>Median</th>',
    '                <th>Smallest</th>',
    '                <th>90th Percentile</th>',
    '                <th>Largest</th>',
    '                <th>Zed &lt; C</th>',
    '              </tr>',
    '            </thead>',
    '            <tbody id="full-suite-audit-tbody">',
    rows,
    '            </tbody>',
    '          </table>',
    '        </div>',
    '        <!-- END:BENCH_AUDIT_TABLE -->',
  ].join('\n');
}

function renderJsDataBlock(audit) {
  const sm = audit.summary_medians;
  const sw = audit.sweep;
  const methodology = {
    curatedCount: audit.curated_count,
    repoSuiteCount: sw.total_audited,
    repoMeasuredCount: sw.complete_measurements,
    repoMismatches: sw.output_mismatches,
    processor: audit.processor,
    compilerRevision: audit.compiler_revision,
    auditDate: audit.audit_date,
    medianCycles: `${sm.cycles_size_1}x-${sm.cycles_size_8}x C`,
    medianInsns: `${sm.instructions_size_1}x-${sm.instructions_size_8}x C`,
    statusNote: audit.status_note,
  };
  const metricsJson = JSON.stringify(audit.metrics, null, 2)
    .split('\n')
    .map((line, i) => (i === 0 ? line : `  ${line}`))
    .join('\n');
  const methJson = JSON.stringify(methodology, null, 2)
    .split('\n')
    .map((line, i) => (i === 0 ? line : `  ${line}`))
    .join('\n');

  return [
    '  // BEGIN:BENCH_AUDIT_DATA',
    `  const SUITE_METHODOLOGY = ${methJson};`,
    `  const AUDIT_METRICS = ${metricsJson};`,
    '  // END:BENCH_AUDIT_DATA',
  ].join('\n');
}

function replaceBlock(src, startMarker, endMarker, replacement, label) {
  const re = new RegExp(
    `[ \\t]*${startMarker.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}[\\s\\S]*?${endMarker.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}`,
  );
  if (!re.test(src)) {
    throw new Error(`Missing sync markers ${startMarker} .. ${endMarker} in ${label}`);
  }
  return src.replace(re, () => replacement);
}

const rawData = JSON.parse(await fs.readFile(dataPath, 'utf8'));
const audit = rawData.audit;

const htmlSrc = await fs.readFile(htmlPath, 'utf8');
const jsSrc = await fs.readFile(jsPath, 'utf8');

const nextHtml = replaceBlock(
  htmlSrc,
  '<!-- BEGIN:BENCH_AUDIT_TABLE -->',
  '<!-- END:BENCH_AUDIT_TABLE -->',
  renderAuditTableHtml(audit),
  'docs/site/benchmarks.html',
);
const nextJs = replaceBlock(
  jsSrc,
  '// BEGIN:BENCH_AUDIT_DATA',
  '// END:BENCH_AUDIT_DATA',
  renderJsDataBlock(audit),
  'docs/site/benchmarks.js',
);

if (checkOnly) {
  if (nextHtml !== htmlSrc || nextJs !== jsSrc) {
    console.error('BENCH_AUDIT_SYNC_DRIFT: run `node scripts/sync_benchmarks_page.mjs` to resync');
    process.exit(1);
  }
  console.log('BENCH_AUDIT_SYNC_OK');
} else {
  await fs.writeFile(htmlPath, nextHtml, 'utf8');
  await fs.writeFile(jsPath, nextJs, 'utf8');
  console.log('BENCH_AUDIT_SYNC_WRITTEN');
}
