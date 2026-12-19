//! Shared pure-Zed `zed_xtask` JIT harness + SplitMix64 PRNG for Wave 44 differential fuzzing.
//!
//! Compiles `zed/tooling/zed_xtask` with a pure fuzz-bridge entrypoint into a single `JitModule`
//! and executes every call under `set_assert_unique_poison(true)`, verifying
//! `live_objects() == 0` and `unique_poison_trips() == 0` after every invocation.

#![forbid(unsafe_code)]

use std::cell::OnceCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{PackageConfig, compile_workspace_file};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

pub type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Deterministic SplitMix64 PRNG for reproducible adversarial input generation.
pub struct SplitMix64(u64);

impl SplitMix64 {
    pub const fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn range(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        (self.next_u64() as usize) % upper
    }

    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.range(items.len())]
    }
}

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn xtask_dir() -> PathBuf {
    repo_root().join("zed/tooling/zed_xtask")
}

pub fn temp_path(tag: &str, ext: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_wave44_{tag}_{}_{}.{ext}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

/// Pure-Zed bridge exposing uniform `Utf8String -> Utf8String` and `int -> int` wrappers
/// for all 5 fuzzed `zed_xtask` subsystems.
pub(crate) const ZED_FUZZ_BRIDGE_SRC: &str = r###"
import num_util.{int_to_dec};
import cov.{check_cov_json_report, meets_min_coverage};
import cov_json.{FileCoverage, MetricCounts, parse_llvm_cov_export};
import lean_gate_lex.{strip_lean_comments_and_strings};
import lean_gate_sha256.{sha256_str};
import mathjax.{validate_markdown_mathjax_with_tables};
import audit_parity_entry.{bench_cov_json_linear, bench_lean_lex_linear, bench_mathjax_linear, bench_sha256_linear};
import plan_dag_validate.{check_plan_dag_text};

fuzz_parse_cov_json(json: Utf8String) -> Utf8String = match parse_llvm_cov_export(json) {
  #err(e) -> "ERR:" ++ e,
  #ok(files) -> {
    empty_fc = FileCoverage(
      filename: "",
      regions: MetricCounts(count: 0, covered: 0),
      functions: MetricCounts(count: 0, covered: 0),
      lines: MetricCounts(count: 0, covered: 0),
    );
    parts = loop i {
      initial acc: [Utf8String] = [];
      while i < files.len;
      f = files[i] else #outOfBounds -> empty_fc;
      row = f.filename
        ++ "|" ++ int_to_dec(f.regions.covered) ++ "/" ++ int_to_dec(f.regions.count)
        ++ "|" ++ int_to_dec(f.functions.covered) ++ "/" ++ int_to_dec(f.functions.count)
        ++ "|" ++ int_to_dec(f.lines.covered) ++ "/" ++ int_to_dec(f.lines.count);
      acc' = acc.push(row);
      acc'
    };
    "OK:" ++ parts.concat("\n")
  },
};

fuzz_check_cov_report(json: Utf8String) -> Utf8String = match check_cov_json_report("", [], json, 1) {
  #err(e) -> "ERR:" ++ e,
  #ok(s) -> "OK:" ++ int_to_dec(s.checked_files),
};

fuzz_meets_cov(covered: int, count: int) -> int = if meets_min_coverage(covered, count) then 1 else 0;

fuzz_lean_lex(src: Utf8String) -> Utf8String = match strip_lean_comments_and_strings(src) {
  #err(e) -> "ERR:" ++ e,
  #ok(out) -> "OK:" ++ out,
};

fuzz_mathjax(text: Utf8String) -> Utf8String = match validate_markdown_mathjax_with_tables("fuzz.md", text) {
  #err(e) -> "ERR:" ++ e,
  #ok(r) -> "OK:" ++ int_to_dec(r.expressions),
};

fuzz_plan_dag(text: Utf8String) -> Utf8String = match check_plan_dag_text(text) {
  #err(e) -> "ERR:" ++ e,
  #ok(s) -> "OK:" ++ int_to_dec(s.total),
};

fuzz_sha256(s: Utf8String) -> Utf8String = sha256_str(s);

w44_bench_cov_json(n: int) -> int = bench_cov_json_linear(n);
w44_bench_lean_lex(n: int) -> int = bench_lean_lex_linear(n);
w44_bench_mathjax(n: int) -> int = bench_mathjax_linear(n);
w44_bench_sha256(n: int) -> int = bench_sha256_linear(n);

w44_bench_plan_dag(n: int) -> int {
  st = loop i {
    initial .rows: [Utf8String] = [
      "## Items by level",
      "| Level | ID | Title | Ring | Size | Needs | Unlocks |",
      "|---|---|---|---|---|---|---|",
    ];
    while i < n;
    a = "R" ++ int_to_dec(i);
    b = "L" ++ int_to_dec(i);
    r0 = rows.push("| 0 | " ++ a ++ " | Done: Root | R0 | S | none | " ++ b ++ " |");
    rows' = r0.push("| 1 | " ++ b ++ " | Done: Leaf | R0 | S | " ++ a ++ " | - |");
  };
  match check_plan_dag_text(st.rows.concat("\n") ++ "\n") { #ok(s) -> s.total, #err(_) -> -1 }
}

main() -> int = 0;
"###;

pub struct ZedXtaskJit {
    jit: JitModule,
    interner: zed_intern::Interner,
}

thread_local! {
    static SHARED_JIT: OnceCell<ZedXtaskJit> = const { OnceCell::new() };
}

pub fn with_shared_jit<R>(f: impl FnOnce(&ZedXtaskJit) -> R) -> R {
    SHARED_JIT.with(|cell| {
        let jit = cell.get_or_init(|| {
            let built = compile_fuzz_bridge();
            assert!(
                built.is_ok(),
                "pure-Zed zed_xtask fuzz bridge failed: {:?}",
                built.err()
            );
            let Ok(j) = built else {
                unreachable!();
            };
            j
        });
        f(jit)
    })
}

fn compile_fuzz_bridge() -> Result<ZedXtaskJit, Box<dyn Error>> {
    let tmp_dir = temp_path("bridge", "dir");
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir)?;
    for ent in fs::read_dir(xtask_dir())? {
        let p = ent?.path();
        if p.is_file() {
            fs::copy(&p, tmp_dir.join(p.file_name().ok_or("missing fname")?))?;
        }
    }
    let entry = tmp_dir.join("wave44_fuzz_bridge.zed");
    fs::write(&entry, ZED_FUZZ_BRIDGE_SRC)?;
    let ws = compile_workspace_file(&entry, PackageConfig::default())?;
    let _ = fs::remove_dir_all(&tmp_dir);
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    if unit.has_errors() {
        return Err(format!(
            "zed_xtask fuzz bridge compile errors:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            enable_proof_opts: true,
        },
    )?;
    Ok(ZedXtaskJit {
        jit,
        interner: unit.interner,
    })
}

impl ZedXtaskJit {
    pub fn call_str_to_str(&self, fn_name: &str, input: &str) -> Result<String, Box<dyn Error>> {
        let sym = self
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing Zed fn `{fn_name}`"))?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        ctx.heap.set_assert_unique_poison(true);
        let arg = ctx.heap.alloc_rope_str_owned(input)?;
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &[&arg])?;
        let text = ctx.heap.inspect_rope_to_string(out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out)?;
        ctx.heap.release(arg)?;
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "[{fn_name}] leaked {} live objects on input len={}",
            ctx.heap.live_objects(),
            input.len()
        );
        assert_eq!(
            ctx.heap.unique_poison_trips(),
            0,
            "[{fn_name}] unique poison trip on input len={}",
            input.len()
        );
        Ok(text)
    }

    pub fn call_two_ints(&self, fn_name: &str, a: i64, b: i64) -> Result<i64, Box<dyn Error>> {
        let sym = self
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing Zed fn `{fn_name}`"))?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        ctx.heap.set_assert_unique_poison(true);
        let wa = OwnedWord::int(a);
        let wb = OwnedWord::int(b);
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &[&wa, &wb])?;
        let val = out
            .as_ref(&ctx.heap)?
            .as_word()
            .as_int()
            .ok_or("expected int return")?;
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
        Ok(val)
    }
}
