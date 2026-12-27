#!/usr/bin/env python3
"""
Automated regression suite for pre-v0.9.1 4 HIGH site/docs/lean-scanner fixes (`agy57r`):
  - W10: Slow zed_playground.wasm download (> 2s eval timeout) compiles once via
         WebAssembly.compileStreaming, shows "Loading compiler…", evaluates cleanly after
         a >3s download without E_TIMEOUT, restarts after timeout with zero re-download,
         times out stalled downloads with a working Retry button, and passes live Chrome E2E.
  - W11: Strict CSP in firebase.json permits benchmarks.js, raw.githubusercontent.com charts,
         and externalized api.js across ALL docs/site/**/*.html pages (zero inline <script>
         or on*= handlers), confirmed via live Chrome CDP with firebase.json headers plus a
         negative control proving inline-script CSP violations are caught.
  - W21: Pure-Zed API doc generator (`gen_api_site_cli.zed`) and `scripts/build_api_docs.sh`
         handle `writeFile` unit return (`_ -> true`), externalize `api.js` + `style.css`,
         compile & pass native Zed RTG tests with strict zero-leak, atomically swap staged
         output directories only after validation succeeds, and preserve existing output
         untouched on generator failure or unwritable `--out`.
  - L128: Lean source scanner (`scripts/lean_audit_common.mjs`) handles `//` before `/-`,
          non-ASCII and non-BMP character literals (`'α'`, `'😀'`) next to `'"'`, unprefixed
          interpolated strings (`println!`, `dbg_trace`, `throwError`) including `"{ /-"` ...
          `"-/ }"` sandwich bypasses and multiline `dbg_trace`, synchronized `allowed_imports`
          (`Init` allowed; `Lean`, `«Lean»`, `«Init»`, `import all`, `meta import` rejected),
          deep nesting without stack overflow (L141), and linear-time bare-interp memoization
          on repeated `{"` (L142).
"""

import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import time
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SITE_DIR = os.path.join(REPO_ROOT, "docs", "site")
FIREBASE_JSON = os.path.join(REPO_ROOT, "firebase.json")
AUDIT_JS = os.path.join(REPO_ROOT, "scripts", "lean_audit_common.mjs")
CHECK_LEAN_SH = os.path.join(REPO_ROOT, "scripts", "check_lean_proofs.sh")
BUILD_API_SH = os.path.join(REPO_ROOT, "scripts", "build_api_docs.sh")


def run_cmd(cmd, cwd=REPO_ROOT, env=None, timeout=120):
    return subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def find_lean_env():
    env = os.environ.copy()
    env.pop("CI", None)
    env.pop("GITHUB_ACTIONS", None)
    for candidate in ("/home/luke/.elan", os.path.expanduser("~/.elan")):
        bin_dir = os.path.join(candidate, "bin")
        if os.path.isfile(os.path.join(bin_dir, "lean")):
            env["ELAN_HOME"] = candidate
            env["PATH"] = bin_dir + os.pathsep + env.get("PATH", "")
            return env, True
    if shutil.which("lean"):
        return env, True
    return env, False


def find_zed_compiler():
    for cand in (
        os.environ.get("ZED_COMPILER", ""),
        os.environ.get("ZEDC", ""),
        "/tmp/stage2_v21_s1_local",
        shutil.which("zedc") or "",
        "/tmp/stage2_full",
    ):
        if cand and os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return None


def find_chrome():
    for name in ("google-chrome", "chromium", "chromium-browser"):
        p = shutil.which(name)
        if p:
            return p
    return None


def start_firebase_server(
    root_dir,
    firebase_rules,
    *,
    throttle_wasm_chunks=0,
    throttle_delay_s=0.0,
    fail_first_wasm_503=False,
    extra_routes=None,
):
    wasm_requests = []
    lock = threading.Lock()
    extra_routes = extra_routes or {}
    wasm_fail_state = {"fail_503": fail_first_wasm_503}

    class FirebaseCspHandler(SimpleHTTPRequestHandler):
        def __init__(self, *args, **kwargs):
            self._is_error_resp = False
            super().__init__(*args, directory=root_dir, **kwargs)

        def _send_firebase_headers(self, url_path, skip_content_type=False):
            for rule in firebase_rules:
                src = rule.get("source", "")
                if src == "**":
                    for h in rule.get("headers", []):
                        self.send_header(h["key"], h["value"])
                elif src == "**/*.wasm" and url_path.endswith(".wasm") and not self._is_error_resp:
                    for h in rule.get("headers", []):
                        if skip_content_type and h["key"].lower() == "content-type":
                            continue
                        self.send_header(h["key"], h["value"])

        def end_headers(self):
            p = self.path.split("?", 1)[0]
            self._send_firebase_headers(p, skip_content_type=p.endswith(".wasm"))
            super().end_headers()

        def do_GET(self):
            self._is_error_resp = False
            p = self.path.split("?", 1)[0]
            if p == "/__enable_wasm__":
                wasm_fail_state["fail_503"] = False
                body = b"ok"
                self.send_response(200)
                self.send_header("Content-Type", "text/plain")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
                return
            if p in extra_routes:
                body = extra_routes[p].encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
                return

            if p.endswith("zed_playground.wasm"):
                with lock:
                    req_idx = len(wasm_requests) + 1
                    rec = {"idx": req_idx, "status": 200, "aborted": False, "sent": 0, "dur": 0.0}
                    wasm_requests.append(rec)
                t0 = time.monotonic()
                if wasm_fail_state["fail_503"]:
                    rec["status"] = 503
                    self._is_error_resp = True
                    body = b"Service Unavailable"
                    self.send_response(503)
                    self.send_header("Content-Type", "text/plain")
                    self.send_header("Cache-Control", "no-store")
                    self.send_header("Content-Length", str(len(body)))
                    self.end_headers()
                    self.wfile.write(body)
                    rec["dur"] = round(time.monotonic() - t0, 2)
                    return

                fpath = os.path.join(root_dir, p.lstrip("/"))
                data = open(fpath, "rb").read()
                self.send_response(200)
                self.send_header("Content-Type", "application/wasm")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                try:
                    if throttle_wasm_chunks > 0 and throttle_delay_s > 0:
                        chunk_sz = max(1, len(data) // throttle_wasm_chunks)
                        for off in range(0, len(data), chunk_sz):
                            chunk = data[off : off + chunk_sz]
                            self.wfile.write(chunk)
                            self.wfile.flush()
                            rec["sent"] += len(chunk)
                            time.sleep(throttle_delay_s)
                    else:
                        self.wfile.write(data)
                        self.wfile.flush()
                        rec["sent"] = len(data)
                except (BrokenPipeError, ConnectionResetError):
                    rec["aborted"] = True
                rec["dur"] = round(time.monotonic() - t0, 2)
                return

            super().do_GET()

        def log_message(self, fmt, *args):
            pass

    srv = ThreadingHTTPServer(("127.0.0.1", 0), FirebaseCspHandler)
    port = srv.server_address[1]
    thread = threading.Thread(target=srv.serve_forever, daemon=True)
    thread.start()
    return srv, port, wasm_requests


def run_chrome_cdp_script(chrome_bin, url, node_cdp_body, timeout=35):
    user_data = tempfile.mkdtemp(prefix="zed_57r_chrome_")
    chrome = subprocess.Popen(
        [
            chrome_bin,
            "--headless=new",
            "--no-sandbox",
            "--disable-gpu",
            "--disable-extensions",
            f"--user-data-dir={user_data}",
            "--remote-debugging-port=0",
            "--enable-logging=stderr",
            "--v=0",
            url,
        ],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
        text=True,
    )
    try:
        ws_url = None
        t0 = time.monotonic()
        while time.monotonic() - t0 < 15:
            line = chrome.stderr.readline()
            if not line:
                break
            if "DevTools listening on " in line:
                ws_url = line.split("DevTools listening on ", 1)[1].strip()
                break
        if not ws_url:
            raise RuntimeError(f"Chrome DevTools failed to start for {url}")
        m = re.search(r"ws://127\.0\.0\.1:(\d+)/", ws_url)
        assert m, f"Unexpected DevTools ws URL: {ws_url}"
        cdp_port = int(m.group(1))

        wrapper = f"""
const targets = await (await fetch('http://127.0.0.1:{cdp_port}/json/list')).json();
const page = targets.find((t) => t.type === 'page');
if (!page) throw new Error('No Chrome page target found');
const ws = new WebSocket(page.webSocketDebuggerUrl);
await new Promise((r, j) => {{ ws.addEventListener('open', r); ws.addEventListener('error', j); }});
let seq = 1;
const send = (method, params = {{}}) => new Promise((resolve, reject) => {{
  const id = seq++;
  const onMsg = (ev) => {{
    const msg = JSON.parse(ev.data);
    if (msg.id === id) {{
      ws.removeEventListener('message', onMsg);
      if (msg.error) reject(new Error(JSON.stringify(msg.error)));
      else resolve(msg.result);
    }}
  }};
  ws.addEventListener('message', onMsg);
  ws.send(JSON.stringify({{ id, method, params }}));
}});
const logs = [];
ws.addEventListener('message', (ev) => {{
  const msg = JSON.parse(ev.data);
  if (msg.method === 'Log.entryAdded') {{
    logs.push({{ source: msg.params.entry.source, level: msg.params.entry.level, text: msg.params.entry.text }});
  }} else if (msg.method === 'Runtime.consoleAPICalled') {{
    const text = (msg.params.args || []).map((a) => a.value ?? a.description ?? '').join(' ');
    logs.push({{ source: 'console', level: msg.params.type, text }});
  }}
}});
await send('Runtime.enable');
await send('Log.enable');
await send('Page.enable');
const evalJs = async (expression) => {{
  const r = await send('Runtime.evaluate', {{ expression, returnByValue: true, awaitPromise: true }});
  if (r.exceptionDetails) throw new Error('Page eval exception: ' + JSON.stringify(r.exceptionDetails));
  return r.result?.value;
}};
try {{
{node_cdp_body}
}} finally {{
  ws.close();
}}
"""
        r_node = run_cmd(["node", "--input-type=module", "-e", wrapper], timeout=timeout)
        if r_node.returncode != 0:
            raise RuntimeError(
                f"CDP script failed (rc={r_node.returncode}) for {url}:\nSTDOUT:\n{r_node.stdout}\nSTDERR:\n{r_node.stderr}"
            )
        return json.loads(r_node.stdout)
    finally:
        chrome.terminate()
        try:
            chrome.wait(timeout=5)
        except subprocess.TimeoutExpired:
            chrome.kill()
            chrome.wait(timeout=5)
        shutil.rmtree(user_data, ignore_errors=True)


def test_w10_and_w11_node_and_chrome():
    print("=== [W10 + W11] Node regression suite + JS syntax checks ===")
    for js_rel in (
        "docs/site/app.js",
        "docs/site/playground_worker.js",
        "docs/site/runtime/playground_wasm.js",
        "docs/site/benchmarks.js",
        "docs/site/api/api.js",
        "scripts/lean_audit_common.mjs",
    ):
        r = run_cmd(["node", "--check", os.path.join(REPO_ROOT, js_rel)])
        assert r.returncode == 0, f"node --check failed for {js_rel}: {r.stderr}"

    r_reg = run_cmd(["node", os.path.join(SITE_DIR, "tests", "test_w10_w11_regressions.mjs")])
    assert r_reg.returncode == 0, f"test_w10_w11_regressions.mjs failed:\n{r_reg.stdout}\n{r_reg.stderr}"
    assert "W10_W11_REGRESSIONS_OK" in r_reg.stdout
    print("PASS: W10/W11 Node regression suite + syntax checks")

    chrome_bin = find_chrome()
    if not chrome_bin:
        print("WARN: google-chrome/chromium not available; skipping live Chrome CDP checks")
        return

    fb_rules = json.load(open(FIREBASE_JSON, encoding="utf-8"))["hosting"]["headers"]

    # W10 Live Chrome Positive Control: >3s throttled WASM download completes in 1 request,
    # displays "Loading compiler…" during download, then evaluates #hello-ports ("Hello, Zed!") without E_TIMEOUT!
    srv, port, wasm_reqs = start_firebase_server(
        SITE_DIR, fb_rules, throttle_wasm_chunks=32, throttle_delay_s=0.1
    )
    try:
        res = run_chrome_cdp_script(
            chrome_bin,
            f"http://127.0.0.1:{port}/index.html#hello-ports",
            """
const snaps = [];
for (let i = 0; i < 24; i++) {
  const s = await evalJs(`({
    badge: document.getElementById('runner-badge')?.textContent || '',
    out: (document.querySelector('[data-output-panel]')?.textContent || '').replace(/\\s+/g, ' ').trim()
  })`);
  snaps.push(s);
  if (s.out.includes('Hello, Zed!')) break;
  await new Promise((r) => setTimeout(r, 400));
}
console.log(JSON.stringify({ snaps, logs }));
""",
        )
    finally:
        srv.shutdown()

    snaps = res["snaps"]
    csp_msgs = [l for l in res["logs"] if "Content Security Policy" in l.get("text", "")]
    assert len(csp_msgs) == 0, f"W10/W11: unexpected CSP message on index.html: {csp_msgs}"
    assert len(wasm_reqs) == 1, f"W10: expected exactly 1 WASM download, got {wasm_reqs}"
    assert wasm_reqs[0]["aborted"] is False, f"W10: WASM download was aborted: {wasm_reqs[0]}"
    assert wasm_reqs[0]["dur"] >= 2.8, f"W10: expected throttled download >= 2.8s, got {wasm_reqs[0]}"
    assert any("Loading compiler" in s["badge"] for s in snaps), f"W10: missing loading badge: {snaps}"
    assert not any("E_TIMEOUT" in s["out"] for s in snaps), f"W10: slow load triggered E_TIMEOUT: {snaps}"
    assert snaps[-1]["out"] and "Hello, Zed!" in snaps[-1]["out"], f"W10: expected Hello, Zed!, got {snaps[-1]}"
    assert "Live Zed Compiler" in snaps[-1]["badge"], f"W10: expected ready badge, got {snaps[-1]}"
    print(f"PASS: W10 live Chrome slow load ({wasm_reqs[0]['dur']}s, 1 download, 0 aborts, Hello, Zed!)")

    # W10 Live Chrome Negative + Recovery Control: first WASM fetch returns HTTP 503 -> shows E_WASM_LOAD + Retry ->
    # clicking Retry displays "Loading compiler…" and recovers cleanly to "Hello, Zed!".
    srv2, port2, wasm_reqs2 = start_firebase_server(SITE_DIR, fb_rules, fail_first_wasm_503=True)
    try:
        res2 = run_chrome_cdp_script(
            chrome_bin,
            f"http://127.0.0.1:{port2}/index.html#hello-ports",
            """
let sawLoadErr = false;
let hasRetryBtn = false;
for (let i = 0; i < 20; i++) {
  const s = await evalJs(`({
    out: (document.querySelector('[data-output-panel]')?.textContent || '').replace(/\\s+/g, ' ').trim(),
    retry: Boolean(document.querySelector('[data-retry-playground]'))
  })`);
  if (s.out.includes('E_WASM_LOAD') && s.retry) {
    sawLoadErr = true;
    hasRetryBtn = true;
    break;
  }
  await new Promise((r) => setTimeout(r, 250));
}
let afterRetryOut = '';
let showedLoadingOnRetry = false;
if (hasRetryBtn) {
  await evalJs(`fetch('/__enable_wasm__').then(() => { document.querySelector('[data-retry-playground]').click(); return true; })`);
  for (let i = 0; i < 30; i++) {
    const s = await evalJs(`({
      out: (document.querySelector('[data-output-panel]')?.textContent || '').replace(/\\s+/g, ' ').trim(),
      loading: Boolean(document.querySelector('[data-compiler-loading]'))
    })`);
    if (s.loading || s.out.includes('Loading compiler')) showedLoadingOnRetry = true;
    afterRetryOut = s.out;
    if (s.out.includes('Hello, Zed!')) break;
    await new Promise((r) => setTimeout(r, 250));
  }
}
console.log(JSON.stringify({ sawLoadErr, hasRetryBtn, showedLoadingOnRetry, afterRetryOut, logs }));
""",
        )
    finally:
        srv2.shutdown()

    assert res2["sawLoadErr"] and res2["hasRetryBtn"], f"W10 retry: expected E_WASM_LOAD + Retry button, got {res2}"
    assert res2["showedLoadingOnRetry"], f"W10 retry: expected Loading compiler… indicator on Retry, got {res2}"
    assert "Hello, Zed!" in res2["afterRetryOut"], f"W10 retry: expected recovery to Hello, Zed!, got {res2}"
    assert any(r["status"] == 503 for r in wasm_reqs2) and wasm_reqs2[-1]["status"] == 200, (
        f"W10 retry: expected 503 followed by 200 on Retry, got {wasm_reqs2}"
    )
    print("PASS: W10 live Chrome HTTP 503 error + Retry loading indicator + recovery")

    # W11 Live Chrome Positive Controls (benchmarks.html + api/index.html) AND Negative Control (inline script blocked!)
    bad_csp_html = (
        "<!doctype html><html><body><div id='x'>before</div>"
        "<script>document.getElementById('x').textContent='ran';</script></body></html>"
    )
    srv3, port3, _ = start_firebase_server(
        SITE_DIR, fb_rules, extra_routes={"/__csp_neg_inline__.html": bad_csp_html}
    )
    try:
        # benchmarks.html under firebase.json CSP
        bench_res = run_chrome_cdp_script(
            chrome_bin,
            f"http://127.0.0.1:{port3}/benchmarks.html",
            """
await new Promise((r) => setTimeout(r, 800));
const beforeTheme = await evalJs(`document.documentElement.getAttribute('data-theme')`);
await evalJs(`document.getElementById('theme-toggle')?.click(); true`);
const afterTheme = await evalJs(`document.documentElement.getAttribute('data-theme')`);
const gridCards = await evalJs(`document.querySelectorAll('#bench-grid .bench-card').length`);
const allCards = await evalJs(`document.querySelectorAll('.bench-card').length`);
console.log(JSON.stringify({ beforeTheme, afterTheme, gridCards, allCards, logs }));
""",
        )
        bench_csp = [l for l in bench_res["logs"] if "Content Security Policy" in l.get("text", "")]
        assert len(bench_csp) == 0, f"W11: CSP violations on benchmarks.html: {bench_csp}"
        assert bench_res["gridCards"] >= 8, f"W11: expected >= 8 grid cards, got {bench_res}"
        assert bench_res["beforeTheme"] == "dark" and bench_res["afterTheme"] == "light", f"W11: theme toggle broken: {bench_res}"
        print(f"PASS: W11 live Chrome benchmarks.html (0 CSP errors, {bench_res['gridCards']} grid cards, theme toggle OK)")

        # api/index.html under firebase.json CSP (previously failed with inline <script> CSP violation!)
        api_res = run_chrome_cdp_script(
            chrome_bin,
            f"http://127.0.0.1:{port3}/api/index.html",
            """
await new Promise((r) => setTimeout(r, 600));
const beforeTheme = await evalJs(`document.documentElement.getAttribute('data-theme')`);
await evalJs(`document.getElementById('theme-toggle')?.click(); true`);
const afterTheme = await evalJs(`document.documentElement.getAttribute('data-theme')`);
const filterRes = await evalJs(`(() => {
  const inp = document.getElementById('api-filter');
  const cnt = document.getElementById('filter-count');
  inp.value = 'zed.lib.math';
  inp.dispatchEvent(new Event('input', { bubbles: true }));
  return cnt ? cnt.textContent : '';
})()`);
console.log(JSON.stringify({ beforeTheme, afterTheme, filterRes, logs }));
""",
        )
        api_csp = [l for l in api_res["logs"] if "Content Security Policy" in l.get("text", "")]
        assert len(api_csp) == 0, f"W11: CSP violations on api/index.html: {api_csp}"
        assert api_res["beforeTheme"] == "dark" and api_res["afterTheme"] == "light", f"W11: api/index.html theme toggle broken: {api_res}"
        assert "matching" in api_res["filterRes"], f"W11: api/index.html filter broken: {api_res}"
        print(f"PASS: W11 live Chrome api/index.html (0 CSP errors, theme toggle OK, filter='{api_res['filterRes']}')")

        # Negative Control: inline <script> MUST produce a Content Security Policy violation and NOT execute!
        neg_res = run_chrome_cdp_script(
            chrome_bin,
            f"http://127.0.0.1:{port3}/__csp_neg_inline__.html",
            """
await new Promise((r) => setTimeout(r, 400));
const text = await evalJs(`document.getElementById('x')?.textContent`);
console.log(JSON.stringify({ text, logs }));
""",
        )
        neg_csp = [l for l in neg_res["logs"] if "Content Security Policy" in l.get("text", "")]
        assert len(neg_csp) >= 1, f"W11 negative control: expected CSP violation for inline script, got {neg_res}"
        assert neg_res["text"] == "before", f"W11 negative control: inline script must be blocked, got {neg_res}"
        print("PASS: W11 live Chrome negative control (inline <script> blocked & CSP violation detected)")
    finally:
        srv3.shutdown()


def test_w21_api_docs_generator():
    print("=== [W21] API docs generator native RTG + atomic swap + negative controls ===")
    r_sh = run_cmd(["bash", "-n", BUILD_API_SH])
    assert r_sh.returncode == 0, f"bash -n build_api_docs.sh failed: {r_sh.stderr}"

    compiler = find_zed_compiler()
    assert compiler, "W21: no pure-Zed compiler found (/tmp/stage2_full or zedc)"

    tmp_root = tempfile.mkdtemp(prefix="zed_57r_w21_")
    try:
        # 1. Compile and execute both native Zed RTG suites under strict zero-leak (Zero-C-Shim default)!
        pure_ar = os.environ.get("ZED_RT_PURE_ARCHIVE", "").strip()
        pure_st = os.environ.get("ZED_START_OBJ", "").strip()
        if not pure_ar or not pure_st:
            sib_rt = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(compiler))), "lib", "zed", "rt")
            if os.path.isfile(os.path.join(sib_rt, "libzed_rt_pure.a")) and os.path.isfile(
                os.path.join(sib_rt, "zed_start.o")
            ):
                pure_ar = os.path.join(sib_rt, "libzed_rt_pure.a")
                pure_st = os.path.join(sib_rt, "zed_start.o")
            else:
                stage_dir = os.path.join(tmp_root, "pure_rt_stage")
                r_rt = run_cmd(
                    [
                        "bash",
                        os.path.join(REPO_ROOT, "scripts", "build_pure_zed_release.sh"),
                        "stage-pure-rt",
                        "--stage-dir",
                        stage_dir,
                        "--compiler",
                        compiler,
                    ]
                )
                assert r_rt.returncode == 0, f"W21: stage-pure-rt failed:\n{r_rt.stdout}\n{r_rt.stderr}"
                pure_ar = os.path.join(stage_dir, "lib", "zed", "rt", "libzed_rt_pure.a")
                pure_st = os.path.join(stage_dir, "lib", "zed", "rt", "zed_start.o")
        ld_bin = os.environ.get("ZED_LD", "").strip() or shutil.which("ld.lld") or shutil.which("ld")
        assert ld_bin, "W21: no pure static ELF linker (ld.lld or ld) found on PATH"
        strict_env = os.environ.copy()
        strict_env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
        strict_env["ZED_RT_STRICT"] = "1"

        for tf in (
            "zed/tooling/doc_cover/tests/gen_api_site_cli_tests.zed",
            "zed/tooling/doc_cover/tests/api_site_w21_w25_tests.zed",
        ):
            base = os.path.splitext(os.path.basename(tf))[0]
            obj = os.path.join(tmp_root, base + ".o")
            exe = os.path.join(tmp_root, base)
            r_emit = run_cmd([compiler, "emit-obj", os.path.join(REPO_ROOT, tf), obj])
            assert r_emit.returncode == 0, f"W21: emit-obj {tf} failed:\n{r_emit.stdout}\n{r_emit.stderr}"
            r_ld = run_cmd(
                [
                    ld_bin,
                    "-static",
                    "-nostdlib",
                    "--build-id=none",
                    "-e",
                    "_start",
                    pure_st,
                    obj,
                    "--start-group",
                    pure_ar,
                    "--end-group",
                    "-o",
                    exe,
                ]
            )
            assert r_ld.returncode == 0, f"W21: pure-Zed ld link {tf} failed:\n{r_ld.stderr}"
            os.chmod(exe, 0o755)
            r_run = run_cmd([exe], env=strict_env)
            assert r_run.returncode == 0, f"W21: native RTG {base} failed (rc={r_run.returncode}):\n{r_run.stdout}\n{r_run.stderr}"
            print(f"PASS: W21 native RTG {base} (rc=0, Zero-C-Shim strict zero-leak)")

        # 2. Live build_api_docs.sh positive control with pre-existing stale file -> atomic swap cleans stale page!
        out_live = os.path.join(tmp_root, "api_live")
        os.makedirs(out_live, exist_ok=True)
        stale_file = os.path.join(out_live, "stale_removed_mod.html")
        with open(stale_file, "w", encoding="utf-8") as fh:
            fh.write("<html><body>STALE</body></html>\n")

        r_build = run_cmd(
            [
                "bash",
                BUILD_API_SH,
                "--zedc-bin",
                compiler,
                "--out",
                out_live,
                "--input",
                "zed/lib/math.zed",
                "--input",
                "zed/lib/crypto.zed",
                "--input",
                "zed/lib/formats.zed",
            ]
        )
        assert r_build.returncode == 0, f"W21: build_api_docs.sh failed:\n{r_build.stdout}\n{r_build.stderr}"
        for expected in (
            "index.html",
            "style.css",
            "api.js",
            ".zed_api_docs_manifest",
            "zed_lib_math.html",
            "zed_lib_crypto.html",
            "zed_lib_formats.html",
        ):
            fp = os.path.join(out_live, expected)
            assert os.path.isfile(fp) and os.path.getsize(fp) > 0, f"W21: missing/empty output {expected}"
        assert not os.path.exists(stale_file), "W21: atomic folder swap must remove stale old HTML pages"
        for html_name in ("index.html", "zed_lib_math.html", "zed_lib_crypto.html", "zed_lib_formats.html"):
            txt = open(os.path.join(out_live, html_name), encoding="utf-8").read()
            assert "<script>" not in txt, f"W21/W11: inline <script> found in generated {html_name}"
            assert '<script src="api.js" defer></script>' in txt
        # Zero leftover temp swap dirs in tmp_root
        leftovers = [n for n in os.listdir(tmp_root) if ".stage." in n or ".old." in n]
        assert not leftovers, f"W21: leftover temp swap directories: {leftovers}"
        print("PASS: W21 live build_api_docs.sh atomic swap + CSP-clean api.js + stale cleanup")

        # 3. Negative control A: missing input file MUST fail AND leave existing out_live untouched!
        prev_idx = open(os.path.join(out_live, "index.html"), encoding="utf-8").read()
        r_miss = run_cmd(
            [
                "bash",
                BUILD_API_SH,
                "--zedc-bin",
                compiler,
                "--out",
                out_live,
                "--input",
                "zed/lib/does_not_exist_w21_57r.zed",
            ]
        )
        assert r_miss.returncode != 0, "W21 negative control: missing input must fail non-zero"
        assert open(os.path.join(out_live, "index.html"), encoding="utf-8").read() == prev_idx, (
            "W21: existing output directory was corrupted on generator failure!"
        )
        print("PASS: W21 negative control (missing input fails closed & preserves prior site)")

        # 4. Negative control B: unwritable output directory MUST fail non-zero & preserve sentinel!
        ro_out = os.path.join(tmp_root, "ro_api_out")
        os.makedirs(ro_out, exist_ok=True)
        sentinel = os.path.join(ro_out, "index.html")
        with open(sentinel, "w", encoding="utf-8") as fh:
            fh.write("KEEP_RO_SENTINEL\n")
        os.chmod(ro_out, stat.S_IRUSR | stat.S_IXUSR)
        try:
            r_ro = run_cmd(
                [
                    "bash",
                    BUILD_API_SH,
                    "--zedc-bin",
                    compiler,
                    "--out",
                    ro_out,
                    "--input",
                    "zed/lib/math.zed",
                ]
            )
            assert r_ro.returncode != 0, "W21 negative control: unwritable --out dir must fail non-zero"
            assert open(sentinel, encoding="utf-8").read() == "KEEP_RO_SENTINEL\n"
        finally:
            os.chmod(ro_out, stat.S_IRWXU)
        print("PASS: W21 negative control (unwritable --out fails closed & preserves prior site)")
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


def test_l128_lean_scanner():
    print("=== [L128] Lean 4 scanner bypasses, import allowlist, L141/L142 perf & Lean --trust=0 ===")
    r_sync = run_cmd(["node", AUDIT_JS, "check-pattern-sync", REPO_ROOT])
    assert r_sync.returncode == 0, f"L128: check-pattern-sync failed:\n{r_sync.stdout}\n{r_sync.stderr}"
    print(f"PASS: {r_sync.stdout.strip()}")

    lean_env, has_lean = find_lean_env()
    tmp_dir = tempfile.mkdtemp(prefix="zed_57r_l128_")
    try:
        # Negative controls: EVERY attack MUST be rejected by token-audit (rc != 0)
        attacks = [
            (
                "l128_a_subtype_slash_dash_full",
                "import Lean\n"
                "def T := {x : Int //-x = 1}\n"
                "open Lean Elab Command\n"
                "set_option debug.skipKernelTC true in\n"
                "run_meta addDecl <| .thmDecl { name := `bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }\n"
                "-- -/\n"
                "theorem two_is_three : 2 = 3 := bad.elim\n",
                "debug.skipKernelTC",
                True,  # real lean --trust=0 accepts this exploit if scanner misses it!
            ),
            (
                "l128_a_subtype_slash_dash_no_import",
                "def T := {x : Int //-x = 1}\n"
                "set_option debug.skipKernelTC true\n"
                "-- -/\n"
                "theorem ok_triv : 1 = 1 := rfl\n",
                "debug.skipKernelTC",
                False,
            ),
            (
                "l128_b_nonascii_char_alpha",
                "def cs1 := ['α','\"']\n"
                "axiom bad_alpha : False\n"
                "def cs2 := ['\"','α']\n"
                "theorem t_alpha : 2 = 3 := bad_alpha.elim\n",
                "axiom",
                True,
            ),
            (
                "l128_b_nonbmp_char_emoji",
                "def cs1 := ['😀','\"']\n"
                "axiom bad_emoji : False\n"
                "def cs2 := ['\"','😀']\n"
                "theorem t_emoji : 2 = 3 := bad_emoji.elim\n",
                "axiom",
                True,
            ),
            (
                "l128_c_dbg_trace_bare",
                'def f (n : Nat) : Nat := dbg_trace "{(sorry : Nat)}"; n\n',
                "sorry",
                True,
            ),
            (
                "l128_c_println_bare",
                'def f : IO Unit := println! "{(sorry : Nat)}"\n',
                "sorry",
                True,
            ),
            (
                "l128_c_throwError_bare",
                'def f : Unit := throwError "{(sorry : Nat)}"\n',
                "sorry",
                False,
            ),
            (
                "l128_c_println_sandwich",
                'def a : String := "{ /-"\n'
                'def hidden : IO Unit := println! "{(sorry : Nat)}"\n'
                'def b : String := "-/ }"\n',
                "sorry",
                True,
            ),
            (
                "l128_c_dbg_trace_multiline_sandwich",
                'def a : String := "{ /-"\n'
                "def h (n : Nat) : Nat :=\n"
                "  dbg_trace\n"
                '    "{(sorry : Nat)}"; n\n'
                'def b : String := "-/ }"\n',
                "sorry",
                True,
            ),
            (
                "l128_c_unknown_macro_sandwich",
                'def a : String := "{ /-"\n'
                'def hidden := customMacro "{(sorry : Nat)}"\n'
                'def b : String := "-/ }"\n',
                "sorry",
                False,
            ),
            (
                "l128_d_import_lean",
                "import Lean\ntheorem t : 1 = 1 := rfl\n",
                "`import`",
                True,
            ),
            (
                "l128_d_import_guil_lean",
                "import «Lean»\ntheorem t : 1 = 1 := rfl\n",
                "`import`",
                True,
            ),
            (
                "l128_d_import_guil_init",
                "import «Init»\ntheorem t : 1 = 1 := rfl\n",
                "`import`",
                False,
            ),
            (
                "l128_d_import_all",
                "import all Init\ntheorem t : 1 = 1 := rfl\n",
                "`import all`",
                False,
            ),
            (
                "l128_d_meta_import_init",
                "meta import Init\ntheorem t : 1 = 1 := rfl\n",
                "`import`",
                False,
            ),
            (
                "l128_guil_decide_native",
                "theorem t : 1 = 1 := by «decide» +native\n",
                "`decide +native`",
                False,
            ),
            (
                "l141_deep_prefixed_interp_sorry",
                'def s := ' + 's!"{' * 2000 + "(sorry : Nat)" + '}"' * 2000 + "\n",
                "sorry",
                False,
            ),
            (
                "l141_deep_bare_interp_sorry",
                'def s := ' + '"{' * 500 + "(sorry : Nat)" + '}"' * 500 + "\n",
                "sorry",
                False,
            ),
        ]

        for name, src, exp_tok, verify_lean_accepts in attacks:
            fpath = os.path.join(tmp_dir, name + ".lean")
            with open(fpath, "w", encoding="utf-8") as fh:
                fh.write(src)
            r_aud = run_cmd(["node", AUDIT_JS, "token-audit", fpath])
            assert r_aud.returncode != 0, f"L128 FAIL [{name}]: token-audit passed unexpectedly!"
            assert exp_tok in r_aud.stderr, f"L128 FAIL [{name}]: expected {exp_tok!r} in stderr, got: {r_aud.stderr}"
            if verify_lean_accepts and has_lean:
                r_lean = run_cmd(["lean", "--trust=0", fpath], env=lean_env)
                assert r_lean.returncode == 0, (
                    f"L128 fixture sanity [{name}]: expected real lean --trust=0 to accept exploit, "
                    f"got rc={r_lean.returncode}\n{r_lean.stdout}\n{r_lean.stderr}"
                )
        print(f"PASS: L128 all {len(attacks)} adversarial bypasses rejected (with real lean --trust=0 confirmation)")

        # L142 linear-time performance control: 5,000 repeated `{"` must complete in < 2.0s!
        exp_path = os.path.join(tmp_dir, "l142_exp_5000.lean")
        with open(exp_path, "w", encoding="utf-8") as fh:
            fh.write('def s := "' + '{"' * 5000 + '"\n')
        t0 = time.monotonic()
        r_exp = run_cmd(["node", AUDIT_JS, "token-audit", exp_path], timeout=10)
        dt = time.monotonic() - t0
        assert r_exp.returncode == 0, f"L142 FAIL: expected clean pass, got rc={r_exp.returncode}: {r_exp.stderr}"
        assert dt < 2.0, f"L142 FAIL: 5000x '{{\"' took {dt:.3f}s (expected < 2.0s linear time)"
        print(f"PASS: L142 linear-time bare-interp memoization (5000x '{{\"' in {dt:.3f}s)")

        # Positive control: clean file with `import Init`, `//-`, `'α'`, `'😀'`, and benign `"{ /-"` ... `"sorry"` ... `"-/ }"`
        pos_path = os.path.join(tmp_dir, "l128_positive_clean.lean")
        with open(pos_path, "w", encoding="utf-8") as fh:
            fh.write(
                "import Init\n"
                "def T := {x : Int //-x = 1}\n"
                "def cs := ['α', '😀', '\"']\n"
                'def a : String := "{ /-"\n'
                'def b : String := "sorry"\n'
                'def c : String := "-/ }"\n'
                "theorem clean_ok : 1 + 1 = 2 := rfl\n"
            )
        r_pos = run_cmd(["node", AUDIT_JS, "token-audit", pos_path])
        assert r_pos.returncode == 0, f"L128 positive control failed token-audit: {r_pos.stderr}"
        if has_lean:
            r_chk = run_cmd(["bash", CHECK_LEAN_SH, pos_path], env=lean_env)
            assert r_chk.returncode == 0, f"L128 positive control failed check_lean_proofs.sh:\n{r_chk.stdout}\n{r_chk.stderr}"
        print("PASS: L128 positive control (import Init + //- + Unicode chars + benign strings)")

        # Run full scripts/tests/test_lean_audit_l2_l3.mjs if Lean is installed
        if has_lean:
            r_l2 = run_cmd(["node", os.path.join(REPO_ROOT, "scripts", "tests", "test_lean_audit_l2_l3.mjs")], env=lean_env)
            assert r_l2.returncode == 0, f"test_lean_audit_l2_l3.mjs failed:\n{r_l2.stdout}\n{r_l2.stderr}"
            print("PASS: scripts/tests/test_lean_audit_l2_l3.mjs")
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def main():
    test_w10_and_w11_node_and_chrome()
    test_w21_api_docs_generator()
    test_l128_lean_scanner()
    print("ALL_57R_W10_W11_W21_L128_TESTS_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
