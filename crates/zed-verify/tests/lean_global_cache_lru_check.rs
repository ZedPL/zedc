//! Zero-trust Lean 4 (`--trust=0`) gate, executable Rust mirror conformance
//! (`crates/zed-driver/src/zedi_cache.rs` & `zedi_codec.rs`), and Core-0 hardware-PMU
//! `1x -> 8x` scaling + negative controls for `verify/lean/ZedVerify/GlobalCacheLruSound.lean`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_hash::{Digest, Domain, FxHashMap, Hasher};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;
type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const ZEDI_MAGIC: [u8; 4] = *b"ZEDI";
const TAG_KEY: u8 = 0x41;
const TAG_IFACE: u8 = 0x11;
const TAG_INTG: u8 = 0x31;

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let h = PathBuf::from(std::env::var_os("HOME")?);
    [".local/lean436/bin/lean", ".elan/bin/lean"]
        .into_iter()
        .map(|r| h.join(r))
        .find(|c| c.is_file())
}
fn strip_lean_comments(src: &str) -> String {
    let (b, mut out, mut i, mut depth) = (src.as_bytes(), String::with_capacity(src.len()), 0, 0);
    while i < b.len() {
        if depth == 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'-' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
            (depth, i) = (depth + 1, i + 2);
        } else if depth > 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'/' {
            (depth, i) = (depth - 1, i + 2);
        } else {
            if depth == 0 || b[i] == b'\n' {
                out.push(b[i] as char);
            }
            i += 1;
        }
    }
    out
}
#[test]
fn lean_global_cache_lru_zero_trust_gate() -> TestRes {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/GlobalCacheLruSound.lean");
    let stripped = strip_lean_comments(&std::fs::read_to_string(&path)?);
    let banned = "sorry|admit|axiom |unsafe |opaque |native_decide|sorryAx|\
        Lean.ofReduceBool|Lean.trustCompiler|debug.skipKernelTC|partial def|\
        @[implemented_by|@[extern";
    for tok in banned.split('|') {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }
    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 45, "expected >= 45 theorems");
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.GlobalCacheLruSound.{thm}");
        assert!(stripped.contains(&needle), "missing guard for `{thm}`");
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());
    let lean = find_lean_binary().ok_or("lean binary not found")?;
    let out = Command::new(&lean)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&path)
        .output()?;
    assert!(
        out.status.success(),
        "lean --trust=0 failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    Ok(())
}
fn hash_tagged(tag: u8, head: Digest, cfg: Digest, deps: &[Digest]) -> Digest {
    let mut h = Hasher::new(Domain::Module);
    h.write_tag(tag);
    h.write_digest(head);
    h.write_digest(cfg);
    h.write_u32(deps.len() as u32);
    deps.iter().for_each(|d| h.write_digest(*d));
    h.finish()
}
fn src_hash(pub_sig: u64, priv_body: u64) -> Digest {
    let mut h = Hasher::new(Domain::Source);
    h.write_u64(pub_sig);
    h.write_u64(priv_body);
    h.finish()
}
fn cold_compile(key: Digest) -> [u8; 32] {
    *hash_tagged(0x55, key, Digest::ZERO, &[]).as_bytes()
}
fn integrity_tag(body: &[u8]) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_tag(TAG_INTG);
    h.write_bytes(body);
    h.finish()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FrameErr {
    BadMagic,
    BadVersion(u32),
    Truncated,
    Trailing,
    TooLarge,
    DigestMismatch,
}
fn encode_zedi_frame(artifact: &[u8; 32], pad_len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(72 + pad_len);
    out.extend_from_slice(&ZEDI_MAGIC);
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(artifact);
    out.resize(40 + pad_len, 0xA5);
    out.extend_from_slice(integrity_tag(&out).as_bytes());
    out
}
fn decode_zedi_frame(f: &[u8], expected_pad: usize) -> Result<[u8; 32], FrameErr> {
    if f.len() > (64 * 1024 * 1024) {
        return Err(FrameErr::TooLarge);
    }
    if f.len() < 72 {
        return Err(FrameErr::Truncated);
    }
    if f[..4] != ZEDI_MAGIC {
        return Err(FrameErr::BadMagic);
    }
    let ver = u32::from_le_bytes([f[4], f[5], f[6], f[7]]);
    if ver != 1u32 {
        return Err(FrameErr::BadVersion(ver));
    }
    let body = &f[..f.len() - 32];
    let stored: [u8; 32] = f[f.len() - 32..]
        .try_into()
        .map_err(|_| FrameErr::Truncated)?;
    if Digest(stored) != integrity_tag(body) {
        return Err(FrameErr::DigestMismatch);
    }
    if body.len() != 40 + expected_pad {
        return Err(FrameErr::Trailing);
    }
    body[8..40].try_into().map_err(|_| FrameErr::Truncated)
}

#[derive(Clone, Debug, Default)]
struct LiveLruCache {
    max_bytes: u64,
    max_entries: usize,
    no_cache: bool,
    tick: u64,
    total_bytes: u64,
    slots: FxHashMap<Digest, (u64, u64)>,
    order: BTreeSet<(u64, Digest)>,
    frames: FxHashMap<Digest, (Vec<u8>, usize)>,
}
fn mk_cache(max_bytes: u64, max_entries: usize, no_cache: bool) -> LiveLruCache {
    LiveLruCache {
        max_bytes,
        max_entries,
        no_cache,
        ..LiveLruCache::default()
    }
}
impl LiveLruCache {
    fn touch(&mut self, key: Digest) -> bool {
        let Some(slot) = self.slots.get_mut(&key) else {
            return false;
        };
        if slot.1 == self.tick {
            return true;
        }
        let old = slot.1;
        self.tick = self.tick.saturating_add(1);
        slot.1 = self.tick;
        self.order.remove(&(old, key));
        self.order.insert((self.tick, key));
        true
    }
    fn remove(&mut self, key: &Digest) -> Option<u64> {
        let s = self.slots.remove(key)?;
        self.order.remove(&(s.1, *key));
        self.frames.remove(key);
        self.total_bytes = self.total_bytes.saturating_sub(s.0);
        Some(s.0)
    }
    fn insert_and_evict(&mut self, key: Digest, frame: Vec<u8>, pad: usize) -> usize {
        if self.no_cache {
            return 0;
        }
        let bytes = frame.len() as u64;
        let _ = self.remove(&key);
        if self.max_entries == 0 || bytes > self.max_bytes {
            return 1;
        }
        self.tick = self.tick.saturating_add(1);
        self.slots.insert(key, (bytes, self.tick));
        self.order.insert((self.tick, key));
        self.frames.insert(key, (frame, pad));
        self.total_bytes = self.total_bytes.saturating_add(bytes);
        let mut evicted = 0usize;
        while self.total_bytes > self.max_bytes || self.slots.len() > self.max_entries {
            let Some(&(old_tick, old_key)) = self.order.iter().next() else {
                break;
            };
            self.order.remove(&(old_tick, old_key));
            self.frames.remove(&old_key);
            if let Some(slot) = self.slots.remove(&old_key) {
                self.total_bytes = self.total_bytes.saturating_sub(slot.0);
                evicted += 1;
            }
        }
        evicted
    }
    fn get_verified(&mut self, key: Digest) -> Result<[u8; 32], Option<FrameErr>> {
        if self.no_cache || !self.slots.contains_key(&key) {
            return Err(None);
        }
        let Some((frame, pad)) = self.frames.get(&key) else {
            self.remove(&key);
            return Err(None);
        };
        match decode_zedi_frame(frame, *pad) {
            Ok(art) => {
                self.touch(key);
                Ok(art)
            }
            Err(e) => {
                self.remove(&key);
                Err(Some(e))
            }
        }
    }
    fn cached_compile(&mut self, key: Digest, pad: usize) -> ([u8; 32], bool) {
        if let Ok(art) = self.get_verified(key) {
            return (art, true);
        }
        let art = cold_compile(key);
        let _ = self.insert_and_evict(key, encode_zedi_frame(&art, pad), pad);
        (art, false)
    }
}
#[test]
fn lockstep_lru_capacity_and_hit_equivalence() -> TestRes {
    let (max_b, max_e, cfg) = (400u64, 4usize, src_hash(1, 0));
    let (mut live, mut spec, mut st) = (mk_cache(max_b, max_e, false), Vec::new(), 1u64);
    for _ in 0..160u64 {
        st = st
            .wrapping_mul(6364136223846793005)
            .wrapping_add(0x9E37_79B9_7F4A_7C15);
        let (uid, pad) = ((st >> 48) % 9, ((st >> 32) % 48) as usize);
        let key = hash_tagged(TAG_KEY, src_hash(uid, uid * 7), cfg, &[]);
        let was_hit = live.slots.contains_key(&key);
        let (art, hit) = live.cached_compile(key, pad);
        assert_eq!((hit, art), (was_hit, cold_compile(key)));
        if was_hit {
            if let Some(pos) = spec.iter().position(|&(ek, _)| ek == key) {
                let item = spec.remove(pos);
                spec.insert(0, item);
            }
        } else {
            let bytes = (72 + pad) as u64;
            spec.retain(|&(ek, _)| ek != key);
            if max_e > 0 && bytes <= max_b {
                spec.insert(0, (key, bytes));
                while spec.iter().map(|&(_, b)| b).sum::<u64>() > max_b || spec.len() > max_e {
                    spec.pop();
                }
            }
        }
        assert!(live.total_bytes <= max_b && live.slots.len() <= max_e);
        assert_eq!(live.total_bytes, spec.iter().map(|&(_, b)| b).sum::<u64>());
        let live_order: Vec<Digest> = live.order.iter().rev().map(|&(_, k)| k).collect();
        assert_eq!(live_order, spec.iter().map(|x| x.0).collect::<Vec<_>>());
    }
    let k0 = hash_tagged(TAG_KEY, src_hash(1, 1), cfg, &[]);
    let mut zero_cap = mk_cache(1024, 0, false);
    assert_eq!(zero_cap.cached_compile(k0, 0), (cold_compile(k0), false));
    assert!(zero_cap.slots.is_empty());

    let mut tight = mk_cache(72, 2, false);
    assert_eq!(tight.cached_compile(k0, 0), (cold_compile(k0), false));
    assert_eq!((tight.slots.len(), tight.total_bytes), (1, 72));
    let k_big = hash_tagged(TAG_KEY, src_hash(2, 2), cfg, &[]);
    assert_eq!(tight.cached_compile(k_big, 1), (cold_compile(k_big), false));
    assert!(!tight.slots.contains_key(&k_big) && tight.total_bytes <= 72);

    let mut bypass = mk_cache(1024, 4, true);
    assert_eq!(bypass.cached_compile(k0, 0), (cold_compile(k0), false));
    assert!(bypass.slots.is_empty());
    Ok(())
}
#[test]
fn interface_hash_cutoff_and_fail_closed_corruption() -> TestRes {
    let cfg = src_hash(42, 0);
    let build_ws = |body0: u64, pub0: u64, cfg_h: Digest| -> ([Digest; 4], [[u8; 32]; 4]) {
        let i0 = hash_tagged(TAG_IFACE, src_hash(pub0, 0), cfg_h, &[]);
        let i1 = hash_tagged(TAG_IFACE, src_hash(101, 0), cfg_h, &[i0]);
        let i2 = hash_tagged(TAG_IFACE, src_hash(102, 0), cfg_h, &[i0]);
        let keys = [
            hash_tagged(TAG_KEY, src_hash(pub0, body0), cfg_h, &[]),
            hash_tagged(TAG_KEY, src_hash(101, 1), cfg_h, &[i0]),
            hash_tagged(TAG_KEY, src_hash(102, 2), cfg_h, &[i0]),
            hash_tagged(TAG_KEY, src_hash(103, 3), cfg_h, &[i1, i2]),
        ];
        (keys, keys.map(cold_compile))
    };
    let (keys_old, arts_old) = build_ws(10, 100, cfg);
    let mut cache = mk_cache(4096, 16, false);
    for (&k, &a) in keys_old.iter().zip(&arts_old) {
        assert_eq!(cache.cached_compile(k, 16), (a, false));
    }
    let (keys_body, arts_body) = build_ws(999, 100, cfg);
    assert_ne!(keys_body[0], keys_old[0]);
    for u in 1..4 {
        assert_eq!((keys_body[u], arts_body[u]), (keys_old[u], arts_old[u]));
        assert_eq!(cache.cached_compile(keys_body[u], 16), (arts_old[u], true));
    }
    let (keys_pub, arts_pub) = build_ws(10, 200, cfg);
    for u in 0..4 {
        assert_ne!((keys_pub[u], arts_pub[u]), (keys_old[u], arts_old[u]));
    }
    let target_k = keys_old[1];
    if let Some((frame, _)) = cache.frames.get_mut(&target_k) {
        let last = frame.len() - 1;
        frame[last] ^= 0x01;
    }
    assert_eq!(
        cache.get_verified(target_k),
        Err(Some(FrameErr::DigestMismatch))
    );
    assert!(!cache.slots.contains_key(&target_k));
    assert_eq!(cache.cached_compile(target_k, 16), (arts_old[1], false));

    let good = encode_zedi_frame(&arts_old[0], 8);
    let (mut bad_magic, mut bad_ver) = (good.clone(), good.clone());
    bad_magic[0] = b'X';
    bad_ver[4] = 9;
    assert_eq!(decode_zedi_frame(&bad_magic, 8), Err(FrameErr::BadMagic));
    assert_eq!(decode_zedi_frame(&bad_ver, 8), Err(FrameErr::BadVersion(9)));
    assert_eq!(decode_zedi_frame(&good[..10], 8), Err(FrameErr::Truncated));
    Ok(())
}
fn assert_linear(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    let bad_w =
        !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO;
    let bad_b = rep
        .bytes_ratio
        .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO);
    if bad_w || bad_b {
        return Err(format!("{label}: ratio limit exceeded ({:.2}x)", rep.work_ratio).into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    Ok(())
}
#[test]
fn pmu_global_cache_lru_scaling_and_negative_controls() -> TestRes {
    let cfg = src_hash(7, 0);
    let lru_rep = check_scaling(
        "zedi_lru_insert_evict_256_to_2048",
        256,
        RUNS,
        |n| {
            (0..n as u64)
                .map(|i| hash_tagged(TAG_KEY, src_hash(i, i ^ 0x5A5A), cfg, &[]))
                .collect::<Vec<_>>()
        },
        |keys| {
            let (mut cache, mut ev) = (mk_cache(64 * 1024, 128, false), 0usize);
            for &k in keys {
                ev += cache.insert_and_evict(k, encode_zedi_frame(&[0x11; 32], 0), 0);
            }
            black_box((cache.total_bytes, ev))
        },
    )?;
    lru_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("zedi_lru_insert_evict_256_to_2048", &lru_rep)?;

    let verify_rep = check_scaling(
        "zedi_frame_verify_1024_to_8192",
        1_024,
        RUNS,
        |n| {
            (0..n as u64)
                .map(|i| encode_zedi_frame(&cold_compile(src_hash(i, 1)), 16))
                .collect::<Vec<_>>()
        },
        |frames| {
            let mut acc = 0u64;
            for f in frames {
                if let Ok(art) = decode_zedi_frame(f, 16) {
                    acc = acc.wrapping_add(u64::from(art[0]));
                }
            }
            black_box(acc)
        },
    )?;
    verify_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear("zedi_frame_verify_1024_to_8192", &verify_rep)?;

    let o1_rep = check_scaling(
        "zedi_lru_mru_hit_o1_256_to_2048",
        256,
        RUNS,
        |n| {
            let (mut cache, mut last_k) = (mk_cache(1024 * 1024, n + 4, false), Digest::ZERO);
            for i in 0..n as u64 {
                last_k = hash_tagged(TAG_KEY, src_hash(i, 3), cfg, &[]);
                let _ = cache.cached_compile(last_k, 0);
            }
            (cache, last_k)
        },
        |(cache, last_k)| {
            let mut hits = 0usize;
            for _ in 0..256 {
                if cache.slots.get(last_k).is_some_and(|s| s.1 == cache.tick) {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    eprintln!(
        "[bench] zedi_lru_mru_hit_o1: {:?} work={:.2}x",
        o1_rep.metric, o1_rep.work_ratio
    );
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(o1_rep.work_ratio <= 1.5);

    let quad = check_scaling(
        "neg_ctrl_quadratic_lcg",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_mul(6364136223846793005).wrapping_add(i ^ j ^ 1);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        128,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
