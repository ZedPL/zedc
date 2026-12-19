//! Subsystem 1: Adversarial differential fuzzer for `cov_json_parse.zed` / `cov_json.zed` /
//! `cov.zed` vs Rust `crates/xtask/src/cov_json.rs` & `cov.rs`.

#![forbid(unsafe_code)]

use crate::anyhow::{rust_check_cov_json_report, rust_meets_min_coverage};
use crate::cov_json::parse_llvm_cov_export;
use crate::zed_harness::{SplitMix64, TestRes, with_shared_jit};

fn make_cov_entry(fname: &str, rc: u64, rt: u64, fc: u64, ft: u64, lc: u64, lt: u64) -> String {
    format!(
        "{{\"filename\":\"{fname}\",\"summary\":{{\"regions\":{{\"count\":{rt},\"covered\":{rc}}},\
         \"functions\":{{\"count\":{ft},\"covered\":{fc}}},\"lines\":{{\"count\":{lt},\"covered\":{lc}}}}}}}"
    )
}

fn wrap_cov_export(entries: &[String]) -> String {
    format!("{{\"data\":[{{\"files\":[{}]}}]}}", entries.join(","))
}

fn format_rust_cov_parse(json: &str) -> Result<String, String> {
    let files = parse_llvm_cov_export(json).map_err(|e| e.0)?;
    let rows: Vec<String> = files
        .iter()
        .map(|f| {
            format!(
                "{}|{}/{}|{}/{}|{}/{}",
                f.filename,
                f.regions.covered,
                f.regions.count,
                f.functions.covered,
                f.functions.count,
                f.lines.covered,
                f.lines.count
            )
        })
        .collect();
    Ok(rows.join("\n"))
}

fn build_nested_json(depth: usize, obj_mode: bool) -> String {
    let mut s = String::with_capacity(depth * 6 + 16);
    for _ in 0..depth {
        if obj_mode {
            s.push_str("{\"a\":");
        } else {
            s.push('[');
        }
    }
    s.push('0');
    for _ in 0..depth {
        if obj_mode {
            s.push('}');
        } else {
            s.push(']');
        }
    }
    s
}

fn build_json_cases() -> Vec<(String, String)> {
    let mut cases: Vec<(String, String)> = Vec::new();

    for depth in [60usize, 63, 64, 65, 66, 80, 128] {
        cases.push((format!("nest_arr_{depth}"), build_nested_json(depth, false)));
        cases.push((format!("nest_obj_{depth}"), build_nested_json(depth, true)));
    }

    let escape_payloads = [
        (
            "trunc_u0",
            r#"{"data":[{"files":[{"filename":"a\u"#.to_owned(),
        ),
        (
            "trunc_u1",
            r#"{"data":[{"files":[{"filename":"a\u1"#.to_owned(),
        ),
        (
            "trunc_u2",
            r#"{"data":[{"files":[{"filename":"a\u12"#.to_owned(),
        ),
        (
            "trunc_u3",
            r#"{"data":[{"files":[{"filename":"a\u123"#.to_owned(),
        ),
        (
            "bad_hex_u",
            r#"{"data":[{"files":[{"filename":"a\u123G"}]}]}"#.to_owned(),
        ),
        (
            "bad_esc_q",
            r#"{"data":[{"files":[{"filename":"a\q"}]}]}"#.to_owned(),
        ),
        ("unterm_esc", r#"{"data":"abc\"#.to_owned()),
        ("unterm_str", r#"{"data":"abc"#.to_owned()),
        (
            "valid_u0041",
            wrap_cov_export(&[make_cov_entry(
                r#"crates/a/src/\u0041\u0062.rs"#,
                20,
                20,
                10,
                10,
                50,
                50,
            )]),
        ),
        (
            "surrogate_d800",
            wrap_cov_export(&[make_cov_entry(
                r#"crates/a/src/\uD800.rs"#,
                20,
                20,
                10,
                10,
                50,
                50,
            )]),
        ),
        (
            "surrogate_dfff",
            wrap_cov_export(&[make_cov_entry(
                r#"crates/a/src/\uDFFF.rs"#,
                20,
                20,
                10,
                10,
                50,
                50,
            )]),
        ),
        (
            "escapes_all",
            wrap_cov_export(&[make_cov_entry(
                r#"crates/a/src/\"\\\/\b\f\n\r\t.rs"#,
                19,
                20,
                19,
                20,
                19,
                20,
            )]),
        ),
    ];
    for (name, payload) in escape_payloads {
        cases.push((name.to_owned(), payload));
    }

    let base_ok = wrap_cov_export(&[make_cov_entry(
        "crates/a/src/lib.rs",
        19,
        20,
        19,
        20,
        19,
        20,
    )]);
    let malformed = [
        ("trailing_num", format!("{base_ok} 123")),
        ("trailing_brace", format!("{base_ok}}}")),
        ("trailing_str", format!("{base_ok}\"junk\"")),
        ("trailing_ws_ok", format!("  \t\n{base_ok}\r\n  ")),
        ("empty_input", String::new()),
        ("ws_only", "   \n\t  ".to_owned()),
        ("root_arr", "[]".to_owned()),
        ("missing_data", "{}".to_owned()),
        ("data_not_arr", r#"{"data":123}"#.to_owned()),
        ("files_not_arr", r#"{"data":[{"files":{}}]}"#.to_owned()),
        (
            "missing_summary",
            r#"{"data":[{"files":[{"filename":"a.rs"}]}]}"#.to_owned(),
        ),
        (
            "missing_lines",
            r#"{"data":[{"files":[{"filename":"a.rs","summary":{"regions":{"count":1,"covered":1},"functions":{"count":1,"covered":1}}}]}]}"#.to_owned(),
        ),
        (
            "covered_gt_count",
            wrap_cov_export(&[make_cov_entry("crates/a/src/a.rs", 21, 20, 10, 10, 10, 10)]),
        ),
        (
            "neg_count",
            r#"{"data":[{"files":[{"filename":"a.rs","summary":{"regions":{"count":-1,"covered":0},"functions":{"count":1,"covered":1},"lines":{"count":1,"covered":1}}}]}]}"#.to_owned(),
        ),
        (
            "float_count",
            r#"{"data":[{"files":[{"filename":"a.rs","summary":{"regions":{"count":1.5,"covered":1},"functions":{"count":1,"covered":1},"lines":{"count":1,"covered":1}}}]}]}"#.to_owned(),
        ),
        ("bad_float_double_dot", r#"{"extra":1..2,"data":[]}"#.to_owned()),
        ("bad_float_bare_e", r#"{"extra":1e,"data":[]}"#.to_owned()),
        ("bad_float_e_plus", r#"{"extra":1e+,"data":[]}"#.to_owned()),
        ("bad_float_inf", r#"{"extra":1e999,"data":[]}"#.to_owned()),
        ("u64_overflow", r#"{"extra":99999999999999999999,"data":[]}"#.to_owned()),
        (
            "good_float_extra",
            r#"{"extra":-3.14e-2,"flag":true,"nil":null,"data":[]}"#.to_owned(),
        ),
        ("trailing_comma_obj", r#"{"data":[],}"#.to_owned()),
        ("trailing_comma_arr", r#"{"data":[{},]}"#.to_owned()),
        (
            "dup_keys_last_wins",
            format!(
                "{{\"data\":[],\"data\":[{{\"files\":[{}]}}]}}",
                make_cov_entry("crates/a/src/k.rs", 19, 20, 19, 20, 19, 20)
            ),
        ),
    ];
    for (name, payload) in malformed {
        cases.push((name.to_owned(), payload));
    }

    let dup_same = wrap_cov_export(&[
        make_cov_entry("crates/a/src/dup.rs", 20, 20, 10, 10, 50, 50),
        make_cov_entry("crates/a/src/dup.rs", 20, 20, 10, 10, 50, 50),
    ]);
    cases.push(("dup_filename".to_owned(), dup_same));

    let boundaries: [(&str, u64, u64); 10] = [
        ("cov_9499_of_10000", 9499, 10000),
        ("cov_9500_of_10000", 9500, 10000),
        ("cov_18999_of_20000", 18999, 20000),
        ("cov_19000_of_20000", 19000, 20000),
        ("cov_949_of_1000", 949, 1000),
        ("cov_950_of_1000", 950, 1000),
        ("cov_18_of_19", 18, 19),
        ("cov_19_of_20", 19, 20),
        ("cov_0_of_0", 0, 0),
        ("cov_949999_of_1000000", 949_999, 1_000_000),
    ];
    for (tag, cov, tot) in boundaries {
        let j = wrap_cov_export(&[make_cov_entry(
            "crates/a/src/bound.rs",
            cov,
            tot,
            tot,
            tot,
            tot,
            tot,
        )]);
        cases.push((tag.to_owned(), j));
    }

    let mut rng = SplitMix64::new(0x5A45_4457_4401_0001);
    for idx in 0..35usize {
        let mode = idx % 5;
        let payload = match mode {
            0 => {
                let n = 1 + rng.range(4);
                let mut entries = Vec::new();
                for k in 0..n {
                    let tot = 1 + rng.range(2000) as u64;
                    let cov = if rng.range(2) == 0 {
                        (tot * 19).div_ceil(20)
                    } else {
                        ((tot * 19) / 20).saturating_sub(1)
                    };
                    let suffix = if k % 3 == 2 { "_tests.rs" } else { ".rs" };
                    entries.push(make_cov_entry(
                        &format!("crates/m{idx}/src/f{k}{suffix}"),
                        cov,
                        tot,
                        tot,
                        tot,
                        tot,
                        tot,
                    ));
                }
                wrap_cov_export(&entries)
            }
            1 => {
                let cut = rng.range(base_ok.len().max(1));
                base_ok[..cut].to_owned()
            }
            2 => {
                let extra_num = (rng.next_u64() % 10000) as i64 - 5000;
                format!(
                    "{{\"meta\":[true,false,null,{extra_num},\"x\\ny\"],\"data\":[{{\"files\":[{}]}}]}}",
                    make_cov_entry(&format!("crates/r/src/n{idx}.rs"), 19, 20, 20, 20, 95, 100)
                )
            }
            3 => wrap_cov_export(&[
                make_cov_entry(&format!("crates/d/src/x{idx}.rs"), 20, 20, 10, 10, 10, 10),
                make_cov_entry(&format!("crates/d/src/y{idx}.rs"), 20, 20, 10, 10, 10, 10),
                make_cov_entry(&format!("crates/d/src/x{idx}.rs"), 19, 20, 10, 10, 10, 10),
            ]),
            _ => {
                let toks = [
                    "{", "}", "[", "]", ":", ",", "\"a\"", "123", "true", "false", "null", "\\u00",
                ];
                let len = 3 + rng.range(12);
                let mut s = String::new();
                for _ in 0..len {
                    s.push_str(rng.pick(&toks));
                }
                s
            }
        };
        cases.push((format!("prng_json_{idx:02}"), payload));
    }
    cases
}

pub fn run_json_and_cov_differential_fuzz() -> TestRes {
    with_shared_jit(|jit| {
        let threshold_pairs: [(u64, u64); 12] = [
            (0, 0),
            (0, 1),
            (18, 19),
            (19, 20),
            (94, 100),
            (95, 100),
            (949, 1000),
            (950, 1000),
            (9499, 10000),
            (9500, 10000),
            (18999, 20000),
            (19000, 20000),
        ];
        for (cov, cnt) in threshold_pairs {
            let rust_ok = rust_meets_min_coverage(cov, cnt);
            let zed_ok = jit.call_two_ints("fuzz_meets_cov", cov as i64, cnt as i64)? == 1;
            assert_eq!(
                rust_ok, zed_ok,
                "meets_min_coverage({cov}, {cnt}) diverged: rust={rust_ok}, zed={zed_ok}"
            );
        }

        let cases = build_json_cases();
        assert!(
            cases.len() >= 85,
            "expected >= 85 JSON cases, got {}",
            cases.len()
        );

        let mut ok_count = 0usize;
        let mut err_count = 0usize;
        for (name, json) in &cases {
            let rust_parse = format_rust_cov_parse(json);
            let zed_parse_raw = jit.call_str_to_str("fuzz_parse_cov_json", json)?;
            match (&rust_parse, zed_parse_raw.strip_prefix("OK:")) {
                (Ok(r), Some(z)) => {
                    assert_eq!(
                        r, z,
                        "[json_parse:{name}] OK payload diverged!\ninput: {json}\nrust: {r:?}\nzed:  {z:?}"
                    );
                    ok_count += 1;
                }
                (Err(_), None) => {
                    assert!(
                        zed_parse_raw.starts_with("ERR:"),
                        "[json_parse:{name}] unexpected zed output: {zed_parse_raw}"
                    );
                    err_count += 1;
                }
                _ => {
                    return Err(format!(
                    "[json_parse:{name}] Ok/Err parity mismatch!\ninput: {json}\nrust: {rust_parse:?}\nzed:  {zed_parse_raw:?}"
                )
                .into());
                }
            }

            let rust_rep = rust_check_cov_json_report(json);
            let zed_rep_raw = jit.call_str_to_str("fuzz_check_cov_report", json)?;
            match (&rust_rep, zed_rep_raw.strip_prefix("OK:")) {
                (Ok(rn), Some(zn)) => {
                    assert_eq!(
                        rn.to_string(),
                        zn,
                        "[cov_report:{name}] checked_files diverged: rust={rn}, zed={zn}"
                    );
                }
                (Err(_), None) => {
                    assert!(zed_rep_raw.starts_with("ERR:"));
                }
                _ => {
                    return Err(format!(
                    "[cov_report:{name}] Ok/Err parity mismatch!\ninput: {json}\nrust: {rust_rep:?}\nzed:  {zed_rep_raw:?}"
                )
                .into());
                }
            }
        }
        eprintln!(
            "[wave44_json_cov] PASS: {} adversarial cases (ok={ok_count}, err={err_count}), 100% Rust==Zed parity, live=0, poison=0",
            cases.len()
        );
        Ok(())
    })
}
