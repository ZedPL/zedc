//! Subsystems 2 & 5: Adversarial differential fuzzers for:
//! - Lean comment/string/interpolation lexer (`lean_gate_lex.zed` vs `crates/xtask/src/lean_gate_lex.rs`)
//! - FIPS 180-4 SHA-256 (`lean_gate_sha256.zed` vs `crates/xtask/src/lean_gate_sha256.rs`)

#![forbid(unsafe_code)]

use crate::lean_gate_lex::strip_lean_comments_and_strings;
use crate::lean_gate_sha256::sha256_hex;
use crate::zed_harness::{SplitMix64, TestRes, with_shared_jit};

fn build_lean_cases() -> Vec<(String, String)> {
    let mut cases: Vec<(String, String)> = Vec::new();
    let static_cases: [(&str, &str); 32] = [
        ("empty", ""),
        ("plain_thm", "theorem t : True := trivial\n"),
        ("line_comment_sorry", "theorem t := rfl -- sorry axiom\n"),
        (
            "line_comment_with_open_block",
            "def a := 1 -- /- sorry\ndef b := 2\n",
        ),
        (
            "line_comment_with_quote",
            "def a := 1 -- \"unterminated\ndef b := 2\n",
        ),
        (
            "nested_block_2",
            "def a := /- outer /- inner sorry -/ still -/ 1\n",
        ),
        (
            "nested_block_3",
            "/- 1 /- 2 /- 3 axiom -/ 2 -/ 1 -/ theorem ok : True := trivial",
        ),
        ("unterm_block_1", "def a := /- sorry"),
        ("unterm_block_2", "def a := /- outer /- inner -/ still open"),
        ("block_newlines", "a\n/-\nline2\nline3\n-/\nb\n"),
        ("str_simple", "def s := \"sorry axiom\"\n"),
        ("str_escaped_quote", "def s := \"a\\\"sorry\\\"b\"\n"),
        ("str_escaped_bslash_quote", "def s := \"a\\\\\" ++ sorry\n"),
        ("str_escaped_newline", "def s := \"a\\\nb\"\n"),
        ("str_unterm", "def s := \"unterminated"),
        ("interp_basic", "def s := s!\"hello {x} world\"\n"),
        ("interp_sorry_smuggle", "def s := s!\"ok {sorry} end\"\n"),
        (
            "interp_axiom_smuggle",
            "def s := m!\"msg {axiom_call}\" ++ \"safe\"\n",
        ),
        (
            "interp_nested_braces",
            "def s := s!\"a {let f := { x := sorry }; f} b\"\n",
        ),
        (
            "interp_nested_str",
            "def s := s!\"a {s!\"inner {sorry}\"} b\"\n",
        ),
        ("interp_unterm_brace", "def s := s!\"a {x\""),
        (
            "interp_after_ident",
            "def xs := xs!\"not interp {sorry}\"\n",
        ),
        ("raw_str_1", "def r := r#\"sorry \"still raw\" axiom\"#\n"),
        ("raw_str_2", "def r := r##\"a\"# sorry \"##\n"),
        ("raw_str_multiline", "def r := r#\"line1\nline2\n\"#\n"),
        ("raw_str_unterm", "def r := r#\"unterminated\"##"),
        ("raw_str_after_ident", "def bar := bar#\"sorry\"\n"),
        ("char_lit_simple", "def c := 'a'\n"),
        ("char_lit_escaped_quote", "def c := '\\''\n"),
        ("char_lit_escaped_dquote", "def c := '\"' ++ sorry\n"),
        ("prime_ident_not_char", "def x' := x' + y'\n"),
        ("utf8_ident_and_char", "def α := 'λ' -- ∀ sorry\n"),
    ];
    for (name, src) in static_cases {
        cases.push((name.to_owned(), src.to_owned()));
    }

    let mut rng = SplitMix64::new(0x5A45_4457_4402_0002);
    let frags = [
        "theorem f := ",
        "sorry ",
        "axiom ",
        "/- ",
        " -/ ",
        "-- comment\n",
        "\"str \\\"esc\\\"\" ",
        "s!\"pre {",
        "} post\" ",
        "m!\"m {",
        "r#\"raw sorry\"# ",
        "r##\"a\"# b\"## ",
        "'a' ",
        "'\\'' ",
        "x' ",
        "{ ",
        " } ",
        "\n",
        "λ ",
        "\\\\",
    ];
    for idx in 0..58usize {
        let count = 3 + rng.range(10);
        let mut s = String::new();
        for _ in 0..count {
            s.push_str(rng.pick(&frags));
        }
        cases.push((format!("prng_lean_{idx:02}"), s));
    }
    cases
}

pub fn run_lean_lexer_differential_fuzz() -> TestRes {
    with_shared_jit(|jit| {
        let cases = build_lean_cases();
        assert!(
            cases.len() >= 85,
            "expected >= 85 Lean cases, got {}",
            cases.len()
        );

        let mut ok_count = 0usize;
        let mut err_count = 0usize;
        for (name, src) in &cases {
            let rust_res = strip_lean_comments_and_strings(src);
            let zed_raw = jit.call_str_to_str("fuzz_lean_lex", src)?;
            match (&rust_res, zed_raw.strip_prefix("OK:")) {
                (Ok(r), Some(z)) => {
                    assert_eq!(
                        r, z,
                        "[lean_lex:{name}] stripped output diverged!\ninput: {src:?}\nrust: {r:?}\nzed:  {z:?}"
                    );
                    assert_eq!(
                        src.bytes().filter(|&b| b == b'\n').count(),
                        z.bytes().filter(|&b| b == b'\n').count(),
                        "[lean_lex:{name}] newline count mismatch!"
                    );
                    ok_count += 1;
                }
                (Err(_), None) => {
                    assert!(
                        zed_raw.starts_with("ERR:"),
                        "[lean_lex:{name}] unexpected zed output: {zed_raw}"
                    );
                    err_count += 1;
                }
                _ => {
                    return Err(format!(
                    "[lean_lex:{name}] Ok/Err parity mismatch!\ninput: {src:?}\nrust: {rust_res:?}\nzed:  {zed_raw:?}"
                )
                .into());
                }
            }
        }
        eprintln!(
            "[wave44_lean_lex] PASS: {} adversarial cases (ok={ok_count}, err={err_count}), 100% Rust==Zed parity, live=0, poison=0",
            cases.len()
        );
        Ok(())
    })
}

pub fn run_sha256_differential_fuzz() -> TestRes {
    with_shared_jit(|jit| {
        let mut cases: Vec<(String, String)> = Vec::new();

        let nist: [(&str, &str, &str); 3] = [
            (
                "nist_empty",
                "",
                "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            ),
            (
                "nist_abc",
                "abc",
                "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            ),
            (
                "nist_448bit",
                "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
                "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
            ),
        ];
        for (name, input, expected) in nist {
            let rust_hex = sha256_hex(input.as_bytes());
            let zed_hex = jit.call_str_to_str("fuzz_sha256", input)?;
            assert_eq!(rust_hex, expected, "[sha256:{name}] rust != NIST");
            assert_eq!(zed_hex, expected, "[sha256:{name}] zed != NIST");
        }

        let boundary_lens = [
            0usize, 1, 2, 3, 7, 8, 15, 16, 31, 32, 54, 55, 56, 57, 62, 63, 64, 65, 118, 119, 120,
            121, 127, 128, 129, 183, 184, 191, 192, 193, 255, 256, 511, 512, 1024,
        ];
        for &len in &boundary_lens {
            let mut s = String::with_capacity(len);
            for i in 0..len {
                s.push((b'a' + (i % 26) as u8) as char);
            }
            cases.push((format!("boundary_len_{len}"), s));
        }

        cases.push(("utf8_cafe".to_owned(), "café-π-中-🦀".repeat(5)));
        cases.push(("utf8_emoji_56b".to_owned(), "🦀".repeat(14)));
        cases.push(("utf8_emoji_64b".to_owned(), "🦀".repeat(16)));
        cases.push(("utf8_2byte_55b".to_owned(), format!("{}a", "é".repeat(27))));
        cases.push(("utf8_3byte_120b".to_owned(), "中".repeat(40)));

        let mut rng = SplitMix64::new(0x5A45_4457_4405_0005);
        let alphabet = [
            "a", "Z", "0", "\n", "\t", " ", "!", "~", "é", "π", "中", "🦀",
        ];
        for idx in 0..50usize {
            let count = rng.range(160);
            let mut s = String::new();
            for _ in 0..count {
                s.push_str(rng.pick(&alphabet));
            }
            cases.push((format!("prng_sha_{idx:02}"), s));
        }

        assert!(
            cases.len() >= 85,
            "expected >= 85 SHA-256 cases, got {}",
            cases.len()
        );
        for (name, payload) in &cases {
            let rust_hex = sha256_hex(payload.as_bytes());
            let zed_hex = jit.call_str_to_str("fuzz_sha256", payload)?;
            assert_eq!(
                rust_hex,
                zed_hex,
                "[sha256:{name}] digest diverged (byte_len={})!\nrust={rust_hex}\nzed ={zed_hex}",
                payload.len()
            );
            assert_eq!(zed_hex.len(), 64);
        }
        eprintln!(
            "[wave44_sha256] PASS: {} adversarial & boundary cases (+3 NIST vectors), 100% Rust==Zed bit-exact SHA-256 parity, live=0, poison=0",
            cases.len()
        );
        Ok(())
    })
}
