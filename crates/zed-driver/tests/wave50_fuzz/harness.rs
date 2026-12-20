//! Shared selfhost linker, SplitMix64 PRNG, and JIT execution harness for Wave 50.
//!
//! Links transitive pure-Zed modules from `zed/selfhost/` into temporary workspaces and runs
//! every JIT call under `set_assert_unique_poison(true)`, enforcing `live_objects() == 0`
//! and `unique_poison_trips() == 0` on every invocation.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, MiddleEndLevel, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_syntax::SyntaxMode;

pub type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Deterministic SplitMix64 PRNG for reproducible adversarial workload generation.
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

    pub fn i64_range(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        let span = (hi - lo) as u64;
        lo + (self.next_u64() % span) as i64
    }
}

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn temp_path(tag: &str, ext: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_wave50_{tag}_{}_{}.{ext}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

/// RAII temporary directory removed automatically on drop.
pub struct TempDirGuard(pub PathBuf);

impl TempDirGuard {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = temp_path(tag, "dir");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn push_imports(src: &str, queue: &mut Vec<String>) {
    let mut in_import = false;
    let mut cur = String::new();
    for raw in src.lines() {
        let ln = raw.trim();
        if !in_import {
            if let Some(rest) = ln.strip_prefix("import ") {
                if let Some(idx) = rest.find(".{") {
                    queue.push(rest[..idx].trim().to_string());
                } else {
                    cur.clear();
                    cur.push_str(rest);
                    in_import = true;
                }
            }
        } else {
            cur.push(' ');
            cur.push_str(ln);
            if let Some(idx) = cur.find(".{") {
                queue.push(cur[..idx].trim().to_string());
                in_import = false;
            } else if ln.contains(';') {
                in_import = false;
            }
        }
    }
}

/// Links `driver_src` against its transitive `zed/selfhost/**/*.zed` dependencies into one
/// standalone pure-Zed source string.
pub fn link_selfhost_driver(tag: &str, driver_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let selfhost = repo_root().join("zed/selfhost");
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let mut seen = BTreeSet::new();
    let mut queue = Vec::new();
    push_imports(driver_src, &mut queue);
    while let Some(mod_path) = queue.pop() {
        if !seen.insert(mod_path.clone()) {
            continue;
        }
        let rel = format!("{}.zed", mod_path.replace('.', "/"));
        let src_file = selfhost.join(&rel);
        if !src_file.is_file() {
            continue;
        }
        let dst_file = tmp.0.join(&rel);
        if let Some(parent) = dst_file.parent() {
            fs::create_dir_all(parent)?;
        }
        let body = fs::read_to_string(&src_file)?;
        push_imports(&body, &mut queue);
        fs::write(&dst_file, body)?;
    }
    let entry = tmp.0.join("_w50_driver.zed");
    fs::write(&entry, driver_src)?;
    let ws = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    if ws.has_errors() {
        let msg = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
        return Err(msg.into());
    }
    Ok(link_workspace_to_source(&ws))
}

/// Compiled pure-Zed JIT module for running many seeded fuzz workloads without recompilation.
pub struct SelfhostJit {
    pub jit: JitModule,
    pub interner: zed_intern::Interner,
}

impl SelfhostJit {
    pub fn compile(tag: &str, driver_src: &str) -> Result<Self, Box<dyn Error>> {
        Self::compile_with(tag, driver_src, MiddleEndLevel::Release, OptLevel::Speed)
    }

    pub fn compile_fast(tag: &str, driver_src: &str) -> Result<Self, Box<dyn Error>> {
        Self::compile_with(tag, driver_src, MiddleEndLevel::Off, OptLevel::Fast)
    }

    fn compile_with(
        tag: &str,
        driver_src: &str,
        middle_end: MiddleEndLevel,
        opt_level: OptLevel,
    ) -> Result<Self, Box<dyn Error>> {
        let linked = link_selfhost_driver(tag, driver_src)?;
        let unit = compile_source_with_mode(
            tag,
            &linked,
            CompileConfig::at(middle_end),
            SyntaxMode::DotAssign,
        )?;
        if unit.has_errors() {
            return Err(format!(
                "[{tag}] compile errors:\n{}",
                unit.render_diagnostics(DiagFormat::Plain)
            )
            .into());
        }
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level,
                atoms: unit.atoms,
                enable_proof_opts: true,
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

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
            "[{fn_name}] leaked {} live objects",
            ctx.heap.live_objects()
        );
        assert_eq!(
            ctx.heap.unique_poison_trips(),
            0,
            "[{fn_name}] unique poison trip"
        );
        Ok(text)
    }
}

/// Shared pure-Zed integer parsing/formatting helpers embedded into bridge sources.
pub const ZED_CODEC_HELPERS: &str = r###"
w50_bytes_str(bs: [int]) -> Utf8String {
  ps = loop i {
    initial .acc: [Utf8String] = [];
    while i < bs.len;
    b = bs[i] else #outOfBounds -> 0;
    acc' = acc.push(if b >= 0 && b <= 127 then from_codepoint(b) else "");
  }.acc;
  ps.concat("")
}

w50_parse_int(s: Utf8String) -> int {
  n = s.byte_len;
  if n == 0 { 0 } else {
    neg = (s.byte_at(0) else #outOfBounds -> 0) == 45;
    start = if neg then 1 else 0;
    st = loop i {
      initial .acc = 0;
      while start + i < n;
      b = s.byte_at(start + i) else #outOfBounds -> 48;
      acc' = if b >= 48 && b <= 57 then acc * 10 + (b - 48) else acc;
    };
    if neg then 0 - st.acc else st.acc
  }
}

w50_int_str(v: int) -> Utf8String = if v == 0 {
  "0"
} else {
  neg = v < 0;
  mag = if neg then 0 - v else v;
  st = loop {
    initial .x = mag;
    initial .ds: [int] = [];
    while x > 0;
    ds' = ds.push(48 + (x mod 10));
    x' = x div 10;
  };
  rev = loop i {
    initial .bs: [int] = if neg then [45] else [];
    while i < st.ds.len;
    idx = st.ds.len - 1 - i;
    bs' = bs.push(st.ds[idx] else #outOfBounds -> 48);
  }.bs;
  w50_bytes_str(rev)
};

w50_split_byte(s: Utf8String, sep: int) -> [Utf8String] {
  n = s.byte_len;
  if n == 0 { [] } else {
    st = loop i {
      initial .parts: [Utf8String] = [];
      initial .cur: [int] = [];
      while i < n;
      b = s.byte_at(i) else #outOfBounds -> 0;
      if b == sep {
        seg = w50_bytes_str(cur);
        parts' = parts.push(seg);
        cur' = [];
      } else {
        cur' = cur.push(b);
      };
    };
    last = w50_bytes_str(st.cur);
    st.parts.push(last)
  }
}

w50_join_ints(xs: [int]) -> Utf8String {
  parts = loop i {
    initial .acc: [Utf8String] = [];
    while i < xs.len;
    acc' = acc.push(w50_int_str(xs[i] else #outOfBounds -> 0));
  }.acc;
  parts.concat(",")
}
"###;
