#!/usr/bin/env node
// Red-Then-Green verification suite for CODEX_AUDIT R6 (`packaging/mise-asdf/bin/list-all`):
// - Fail-closed on curl/transfer failure, HTTP error status, empty body, invalid/non-array JSON
// - Follows GitHub `Link: <...>; rel="next"` pagination even when page size < PER_PAGE
// - Preserves fallback `?page=N` pagination when `Link` header is absent
// - Rejects HTTPS -> HTTP downgrade in `Link` next header and fails closed on MAX_PAGES overflow
import assert from "node:assert/strict";
import fsp from "node:fs/promises";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import { spawn } from "node:child_process";
import { fileURLToPath } from "node:url";

const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const listAllBin = path.join(repoRoot, "packaging/mise-asdf/bin/list-all");

function runCmd(cmd, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, {
      cwd: opts.cwd,
      env: opts.env,
      stdio: ["ignore", "pipe", "pipe"],
    });
    let stdout = "";
    let stderr = "";
    child.stdout.on("data", (d) => { stdout += d.toString(); });
    child.stderr.on("data", (d) => { stderr += d.toString(); });
    child.on("error", reject);
    child.on("close", (status, signal) => resolve({ status, signal, stdout, stderr }));
  });
}

async function withServer(handler, fn) {
  const server = http.createServer(handler);
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  const { port } = server.address();
  const baseUrl = `http://127.0.0.1:${port}`;
  try {
    return await fn(baseUrl);
  } finally {
    await new Promise((resolve) => server.close(resolve));
  }
}

// ============================================================================
// 1. Failing curl stub in PATH MUST fail closed (non-zero rc, empty stdout)
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-r6-curlfail-"));
  try {
    const fakeCurl = path.join(tmpDir, "curl");
    await fsp.writeFile(fakeCurl, "#!/usr/bin/env sh\necho 'simulated network error' >&2\nexit 22\n", {
      mode: 0o755,
    });
    const r = await runCmd(listAllBin, [], {
      env: { ...process.env, PATH: `${tmpDir}:${process.env.PATH}` },
    });
    assert.notEqual(r.status, 0, "R6: failing curl stub must exit non-zero");
    assert.equal(r.stdout.trim(), "", `R6: failing curl must emit empty stdout, got: ${r.stdout}`);
    assert.ok(r.stderr.length > 0, "R6: failing curl must report error to stderr");
    console.log("PASS: R6-1 failing curl stub fails closed with empty stdout");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
}

// ============================================================================
// 2. HTTP 404/500 & non-array JSON rate-limit body MUST fail closed
// ============================================================================
await withServer((req, res) => {
  if (req.url.startsWith("/notfound")) {
    res.writeHead(404, { "Content-Type": "application/json" });
    res.end(JSON.stringify({ message: "Not Found" }));
  } else if (req.url.startsWith("/ratelimit")) {
    res.writeHead(200, { "Content-Type": "application/json" });
    res.end(JSON.stringify({ message: "API rate limit exceeded" }));
  } else if (req.url.startsWith("/badjson")) {
    res.writeHead(200, { "Content-Type": "application/json" });
    res.end("[{\"tag_name\":\"v0.9.0\"");
  } else {
    res.writeHead(200, { "Content-Type": "application/json" });
    res.end("");
  }
}, async (baseUrl) => {
  for (const ep of ["/notfound", "/ratelimit", "/badjson", "/empty"]) {
    const r = await runCmd(listAllBin, [], {
      env: { ...process.env, ZED_RELEASES_API_URL: `${baseUrl}${ep}` },
    });
    assert.notEqual(r.status, 0, `R6: ${ep} must fail closed (got rc=0)`);
    assert.equal(r.stdout.trim(), "", `R6: ${ep} must emit empty stdout, got: ${r.stdout}`);
  }
  console.log("PASS: R6-2 HTTP error, non-array JSON, malformed JSON, and empty body fail closed");
});

// ============================================================================
// 3. Multi-page GitHub `Link: <...>; rel="next"` pagination (count < PER_PAGE!)
// ============================================================================
{
  const seenUrls = [];
  await withServer((req, res) => {
    seenUrls.push(req.url);
    const u = new URL(req.url, "http://127.0.0.1");
    const base = `http://${req.headers.host}`;
    const cursor = u.searchParams.get("cursor");
    if (!cursor) {
      // Page 1: only 2 items (< default PER_PAGE=100), MUST follow Link rel="next"!
      res.writeHead(200, {
        "Content-Type": "application/json",
        Link: `<${base}/releases?cursor=p2>; rel="next", <${base}/releases?cursor=p3>; rel="last"`,
      });
      res.end(JSON.stringify([
        { tag_name: "v0.10.0", draft: false },
        { tag_name: "v0.9.2-draft", draft: true },
        { tag_name: "v0.10.0-rc1", draft: false },
      ]));
    } else if (cursor === "p2") {
      // Page 2: lowercase `link:` header with prev before next + unquoted rel=next
      res.writeHead(200, {
        "Content-Type": "application/json",
        link: `<${base}/releases>; rel="prev", <${base}/releases?cursor=p3>; rel="next"`,
      });
      res.end(JSON.stringify([
        { tag_name: "v0.9.1", draft: false },
        { tag_name: "not-a-v-tag", draft: false },
        { tag_name: "v0.9.1-rc1", draft: false },
      ]));
    } else if (cursor === "p3") {
      // Page 3: Link header WITHOUT rel="next" -> stop cleanly
      res.writeHead(200, {
        "Content-Type": "application/json",
        Link: `<${base}/releases?cursor=p2>; rel="prev", <${base}/releases>; rel="first"`,
      });
      res.end(JSON.stringify([
        { tag_name: "v0.8.0", draft: false },
        { tag_name: "v0.9.0", draft: false },
        { tag_name: "v0.9.1", draft: false }, // duplicate across pages -> deduplicated
      ]));
    } else {
      res.writeHead(404);
      res.end("unexpected cursor");
    }
  }, async (baseUrl) => {
    const r = await runCmd(listAllBin, [], {
      env: { ...process.env, ZED_RELEASES_API_URL: `${baseUrl}/releases` },
    });
    assert.equal(r.status, 0, `R6: Link pagination failed: rc=${r.status} stderr=${r.stderr}`);
    assert.equal(seenUrls.length, 3, `R6: expected 3 Link-paginated requests, saw ${JSON.stringify(seenUrls)}`);
    assert.deepEqual(
      r.stdout.trim().split("\n"),
      ["0.8.0", "0.9.0", "0.9.1-rc1", "0.9.1", "0.10.0-rc1", "0.10.0"],
      `R6: multi-page Link results mismatch: ${r.stdout}`,
    );
    console.log("PASS: R6-3 multi-page GitHub Link rel=next pagination (3 pages, dedup, semver sort)");
  });
}

// ============================================================================
// 4. Fallback multi-page pagination (no Link header, ZED_RELEASES_PER_PAGE=2)
// ============================================================================
{
  const pages = new Map([
    ["1", [{ tag_name: "v0.9.2", draft: false }, { tag_name: "v0.9.1", draft: false }]],
    ["2", [{ tag_name: "v0.9.0", draft: false }, { tag_name: "v0.8.5", draft: false }]],
    ["3", [{ tag_name: "v0.8.0", draft: false }]],
  ]);
  await withServer((req, res) => {
    const u = new URL(req.url, "http://127.0.0.1");
    const p = u.searchParams.get("page") || "1";
    const body = pages.get(p) || [];
    res.writeHead(200, { "Content-Type": "application/json" });
    res.end(JSON.stringify(body));
  }, async (baseUrl) => {
    const r = await runCmd(listAllBin, [], {
      env: {
        ...process.env,
        ZED_RELEASES_API_URL: `${baseUrl}/releases`,
        ZED_RELEASES_PER_PAGE: "2",
      },
    });
    assert.equal(r.status, 0, `R6: fallback pagination failed: ${r.stderr}`);
    assert.deepEqual(
      r.stdout.trim().split("\n"),
      ["0.8.0", "0.8.5", "0.9.0", "0.9.1", "0.9.2"],
      "R6: fallback page-count pagination must collect all 3 pages",
    );
    console.log("PASS: R6-4 fallback per_page pagination without Link header");
  });
}

// ============================================================================
// 5. Fail closed when MAX_PAGES is exceeded while rel="next" still exists
// ============================================================================
await withServer((req, res) => {
  const base = `http://${req.headers.host}`;
  res.writeHead(200, {
    "Content-Type": "application/json",
    Link: `<${base}/releases?cursor=more>; rel="next"`,
  });
  res.end(JSON.stringify([{ tag_name: "v0.9.0", draft: false }]));
}, async (baseUrl) => {
  const r = await runCmd(listAllBin, [], {
    env: {
      ...process.env,
      ZED_RELEASES_API_URL: `${baseUrl}/releases`,
      ZED_RELEASES_MAX_PAGES: "2",
    },
  });
  assert.notEqual(r.status, 0, "R6: exceeding MAX_PAGES with rel=next must fail closed");
  assert.equal(r.stdout.trim(), "", "R6: MAX_PAGES overflow must not print truncated version list");
  console.log("PASS: R6-5 MAX_PAGES overflow fails closed without truncating releases");
});

// ============================================================================
// 6. Fail closed on HTTPS -> HTTP downgrade in Link rel="next" header
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-r6-downgrade-"));
  try {
    const fakeCurl = path.join(tmpDir, "curl");
    await fsp.writeFile(
      fakeCurl,
      [
        "#!/usr/bin/env sh",
        "hdr=''",
        "out=''",
        "while [ $# -gt 0 ]; do",
        "  case \"$1\" in",
        "    -D) hdr=\"$2\"; shift 2 ;;",
        "    -o) out=\"$2\"; shift 2 ;;",
        "    *) shift ;;",
        "  esac",
        "done",
        "printf 'HTTP/1.1 200 OK\\r\\nLink: <http://evil.example/page2>; rel=\"next\"\\r\\n\\r\\n' > \"$hdr\"",
        "printf '[{\"tag_name\":\"v0.9.1\",\"draft\":false}]\\n' > \"$out\"",
        "",
      ].join("\n"),
      { mode: 0o755 },
    );
    const r = await runCmd(listAllBin, [], {
      env: {
        ...process.env,
        PATH: `${tmpDir}:${process.env.PATH}`,
        ZED_RELEASES_API_URL: "https://api.github.com/repos/ZedPL/zedc/releases",
      },
    });
    assert.notEqual(r.status, 0, "R6: HTTPS->HTTP downgrade in Link rel=next must fail closed");
    assert.equal(r.stdout.trim(), "", "R6: downgrade error must emit empty stdout");
    console.log("PASS: R6-6 HTTPS->HTTP Link rel=next downgrade rejected fail-closed");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
}

console.log("ALL_MISE_LIST_ALL_R6_TESTS_PASSED");
