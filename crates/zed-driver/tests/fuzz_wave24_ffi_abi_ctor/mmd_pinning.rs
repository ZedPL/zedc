//! Family 3 (40 cases): `-MMD` transitive C-header BLAKE3-256 pinning fuzzer:
//! multi-level `#include` chains, CRLF/LF continuations, GNU Make escapes,
//! deduplication & canonicalization, aggregate & digest tamper detection,
//! header-set addition/removal rejection, malformed depfiles, real `cc -MMD`,
//! and combined binary+header security audit.

use std::error::Error;
use std::fs;
use std::path::Path;
use std::process::Command;

use zed_codegen::ffi_ctor_audit::{
    CtorAuditPolicy, HeaderPinError, audit_ffi_binary_and_headers, compute_header_pin_aggregate,
    parse_mmd_depfile, pin_headers_from_depfile, pin_headers_via_cc_mmd, verify_header_pins,
};

use crate::{Rng, TempDirGuard};

fn run_depfile_parse_and_escape_cases() -> Result<usize, Box<dyn Error>> {
    let mut passed = 0usize;

    // Cases 0..10: malformed depfiles MUST fail closed with HeaderPinError::MalformedDepfile.
    let bad_depfiles: [(&str, &str); 10] = [
        ("empty", ""),
        ("whitespace_only", "   \n\t\r\n "),
        ("nul_byte", "a.o: foo.h\0bar.h\n"),
        ("missing_colon", "unit.o foo.h bar.h\n"),
        ("empty_target", "   : foo.h\n"),
        ("zero_deps", "unit.o:   \n"),
        ("zero_deps_cont", "unit.o: \\\n   \n"),
        ("dangling_backslash", "unit.o: foo.h \\"),
        ("escaped_colon_only", "unit\\:o foo.h\n"),
        ("nul_in_target", "a\0b.o: foo.h\n"),
    ];
    for (label, raw) in bad_depfiles {
        let res = parse_mmd_depfile(raw);
        assert!(
            matches!(res, Err(HeaderPinError::MalformedDepfile(_))),
            "{label}: expected MalformedDepfile, got {res:?}"
        );
        passed += 1;
    }

    // Cases 10..18: valid tricky GNU Make escapes, continuations, dedup & sort invariance.
    let valid_cases: [(&str, &str, Vec<&str>); 8] = [
        ("simple", "a.o: b.h a.h\n", vec!["a.h", "b.h"]),
        (
            "lf_cont",
            "a.o: c.h \\\n b.h \\\n a.h\n",
            vec!["a.h", "b.h", "c.h"],
        ),
        ("crlf_cont", "a.o: z.h \\\r\n  y.h\r\n", vec!["y.h", "z.h"]),
        (
            "spaces",
            "a.o: my\\ hdr.h other\\ file.h\n",
            vec!["my hdr.h", "other file.h"],
        ),
        (
            "dollar",
            "a.o: cost$$1.h a$$b$$c.h\n",
            vec!["a$b$c.h", "cost$1.h"],
        ),
        (
            "hash_colon",
            "out\\:1.o: dir\\#1/a\\:b.h\n",
            vec!["dir#1/a:b.h"],
        ),
        ("backslash", "a.o: p\\\\q.h\n", vec!["p\\q.h"]),
        (
            "dedup",
            "a.o: dup.h dup.h \\\n dup.h uniq.h\n",
            vec!["dup.h", "uniq.h"],
        ),
    ];
    for (label, raw, exp) in valid_cases {
        let (_tgt, deps) = parse_mmd_depfile(raw).map_err(|e| format!("{label}: {e}"))?;
        let exp_s: Vec<String> = exp.into_iter().map(str::to_owned).collect();
        assert_eq!(deps, exp_s, "{label}: deps mismatch");
        passed += 1;
    }

    Ok(passed)
}

fn run_blake3_pin_and_tamper_cases(rng: &mut Rng) -> Result<usize, Box<dyn Error>> {
    let dir = TempDirGuard::new("mmd_tamper")?;
    let mut passed = 0usize;

    // Cases 18..28: 10 randomized multi-header manifests verifying determinism,
    // single-byte tamper -> DigestMismatch, aggregate tamper -> AggregateMismatch,
    // added/removed header -> HeaderSetMismatch.
    for idx in 0..10 {
        let sub = dir.path().join(format!("case_{idx}"));
        fs::create_dir_all(&sub)?;
        let count = 2 + rng.range(5);
        let mut dep = format!("unit_{idx}.o:");
        let mut hdr_paths = Vec::with_capacity(count);
        for h in 0..count {
            let name = format!("h_{idx}_{h}.h");
            let p = sub.join(&name);
            let content = format!("#define W24_C_{idx}_{h} {}\n", rng.next_u64() % 10_000);
            fs::write(&p, &content)?;
            dep.push_str(&format!(" \\\n  {name}"));
            hdr_paths.push((p, content));
        }
        dep.push('\n');

        let m1 = pin_headers_from_depfile(&dep, &sub)?;
        let m2 = pin_headers_from_depfile(&dep, &sub)?;
        assert_eq!(m1, m2);
        assert_eq!(m1.entries.len(), count);
        assert_eq!(m1.aggregate_blake3_hex.len(), 64);
        assert_eq!(
            m1.aggregate_blake3_hex,
            compute_header_pin_aggregate(&m1.target, &m1.entries)
        );
        verify_header_pins(&m1, &dep, &sub)?;

        // Tamper 1 byte in one header -> DigestMismatch.
        let victim = rng.range(count);
        let (vp, orig) = &hdr_paths[victim];
        fs::write(vp, format!("{orig}// tamper\n"))?;
        assert!(matches!(
            verify_header_pins(&m1, &dep, &sub),
            Err(HeaderPinError::DigestMismatch { .. })
        ));
        fs::write(vp, orig)?;

        // Aggregate mismatch check.
        let mut bad_agg = m1.clone();
        bad_agg.aggregate_blake3_hex = "f".repeat(64);
        assert!(matches!(
            verify_header_pins(&bad_agg, &dep, &sub),
            Err(HeaderPinError::AggregateMismatch { .. })
        ));

        // Header-set mismatch (drop last header from depfile).
        let trimmed_dep = format!("unit_{idx}.o: h_{idx}_0.h\n");
        assert!(matches!(
            verify_header_pins(&m1, &trimmed_dep, &sub),
            Err(HeaderPinError::HeaderSetMismatch { .. })
        ));
        passed += 1;
    }

    // Cases 28..33: 5 missing-file IoRead fail-closed checks.
    for idx in 0..5 {
        let missing_dep = format!("u.o: nonexistent_hdr_{idx}.h\n");
        assert!(matches!(
            pin_headers_from_depfile(&missing_dep, dir.path()),
            Err(HeaderPinError::IoRead { .. })
        ));
        passed += 1;
    }

    Ok(passed)
}

fn run_real_cc_mmd_and_combined_audit_cases() -> Result<usize, Box<dyn Error>> {
    let dir = TempDirGuard::new("cc_mmd")?;
    let inc = dir.path().join("inc");
    fs::create_dir_all(&inc)?;
    let mut passed = 0usize;

    // Cases 33..40: 7 real `cc -MMD` transitive include-chain pinning + binary audit checks.
    for depth in 1..=7usize {
        let sub = dir.path().join(format!("d{depth}"));
        let sub_inc = sub.join("inc");
        fs::create_dir_all(&sub_inc)?;
        fs::write(sub_inc.join("h0.h"), format!("#define ZED_D0 {depth}\n"))?;
        for k in 1..depth {
            fs::write(
                sub_inc.join(format!("h{k}.h")),
                format!(
                    "#include \"h{}.h\"\n#define ZED_D{k} (ZED_D{} + {k})\n",
                    k - 1,
                    k - 1
                ),
            )?;
        }
        let src_c = sub.join("unit.c");
        let obj_o = sub.join("unit.o");
        fs::write(
            &src_c,
            format!(
                "#include \"h{}.h\"\nint zed_fn_{depth}(int x) {{ return x + ZED_D{}; }}\n",
                depth - 1,
                depth - 1
            ),
        )?;
        let st = Command::new("cc")
            .args(["-c", "-O2", "-I"])
            .arg(&sub_inc)
            .arg("-o")
            .arg(&obj_o)
            .arg(&src_c)
            .status()?;
        assert!(st.success(), "cc failed at depth {depth}");

        let pinned = pin_headers_via_cc_mmd(Path::new("cc"), &src_c, &[&sub_inc], &sub)?;
        assert!(pinned.entries.len() >= depth);
        let dep_text = fs::read_to_string(sub.join("zed_ffi_headers.d"))?;
        let combined = audit_ffi_binary_and_headers(
            &obj_o,
            &CtorAuditPolicy::strict(),
            &dep_text,
            &sub,
            Some(&pinned),
        )?;
        assert!(!combined.binary.waived && combined.headers == pinned);

        // Tamper leaf h0.h -> combined audit MUST fail closed!
        fs::write(sub_inc.join("h0.h"), "#define ZED_D0 99999\n")?;
        assert!(
            audit_ffi_binary_and_headers(
                &obj_o,
                &CtorAuditPolicy::strict(),
                &dep_text,
                &sub,
                Some(&pinned),
            )
            .is_err()
        );
        passed += 1;
    }

    Ok(passed)
}

pub(crate) fn run_40_cases() -> Result<usize, Box<dyn Error>> {
    let mut rng = Rng::new(0x2403_D3DF);
    let mut total = 0usize;
    total += run_depfile_parse_and_escape_cases()?;
    total += run_blake3_pin_and_tamper_cases(&mut rng)?;
    total += run_real_cc_mmd_and_combined_audit_cases()?;
    assert_eq!(total, 40, "Family 3 must execute exactly 40 cases");
    Ok(total)
}
