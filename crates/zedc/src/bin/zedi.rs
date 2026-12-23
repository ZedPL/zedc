//! Standalone `zedi` ("Jedi") interpreter, JIT script runner, and REPL binary
//! (`design/06-05 §5.1`).
//!
//! - `zedi` -> interactive REPL (`zedc repl --dot-assign`)
//! - `zedi -e '<expr>'` -> evaluate expression/snippet directly
//! - `zedi [--interp] <script.zed> [args...]` -> run Zed script natively (JIT or `--interp`)
//! - `zedi -` -> execute Zed script piped on `stdin`

#![forbid(unsafe_code)]

use std::ffi::OsString;
use std::process::ExitCode;

fn print_help() {
    println!(
        "zedi {} — Zed interpreter, JIT script runner, and interactive REPL\n\
         \n\
         Usage:\n\
         \x20 zedi [OPTIONS]                  Start interactive Zed REPL\n\
         \x20 zedi [OPTIONS] <SCRIPT> [ARGS]  Execute a .zed script (JIT default, --interp for interpreter)\n\
         \x20 zedi -e <EXPR>                  Evaluate an inline Zed expression or snippet\n\
         \x20 zedi -                          Read and execute Zed code from stdin\n\
         \n\
         Options:\n\
         \x20 -e, --eval <CODE>  Evaluate inline Zed expression/code\n\
         \x20 --interp           Execute using the pure ZIR/kernel interpreter instead of JIT\n\
         \x20 --batch            Suppress interactive REPL prompts\n\
         \x20 --json             Emit structured JSON output\n\
         \x20 -h, --help         Print this help message\n\
         \x20 -V, --version      Print version information",
        env!("CARGO_PKG_VERSION")
    );
}

fn main() -> ExitCode {
    let raw: Vec<OsString> = std::env::args_os().skip(1).collect();
    if raw.first().map(OsString::as_os_str)
        == Some(std::ffi::OsStr::new(zed_rt::ZED_ISOLATE_WORKER_ARG))
    {
        return ExitCode::from(zed_rt::run_ffi_isolate_child_worker() as u8);
    }

    let mut interp = false;
    let mut batch = false;
    let mut json = false;
    let mut eval_code: Option<String> = None;
    let mut script: Option<OsString> = None;
    let mut script_args: Vec<OsString> = Vec::new();
    let mut i = 0usize;

    while i < raw.len() {
        let arg = &raw[i];
        let s = arg.to_string_lossy();
        if script.is_some() {
            script_args.push(arg.clone());
            i += 1;
            continue;
        }
        match s.as_ref() {
            "-h" | "--help" => {
                print_help();
                return ExitCode::SUCCESS;
            }
            "-V" | "--version" => {
                println!("zedi {}", env!("CARGO_PKG_VERSION"));
                return ExitCode::SUCCESS;
            }
            "--interp" => interp = true,
            "--batch" => batch = true,
            "--json" => json = true,
            "-e" | "--eval" => {
                let Some(code) = raw.get(i + 1) else {
                    eprintln!("Error: `zedi {s}` requires a code argument");
                    return ExitCode::from(2);
                };
                eval_code = Some(code.to_string_lossy().into_owned());
                i += 1;
            }
            "--" => {
                if let Some(next) = raw.get(i + 1) {
                    script = Some(next.clone());
                    script_args.extend(raw[i + 2..].iter().cloned());
                }
                break;
            }
            "-" => {
                batch = true;
                break;
            }
            _ => script = Some(arg.clone()),
        }
        i += 1;
    }

    if let Some(code) = eval_code {
        let mut payload = String::new();
        if interp {
            payload.push_str(":mode interp\n");
        }
        payload.push_str(&code);
        payload.push('\n');
        return match zedc::repl_cmd::run_repl_script(&payload, true, json, 1024) {
            Ok(out) => {
                print!("{out}");
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("Error: {err:#}");
                ExitCode::FAILURE
            }
        };
    }

    let mut delegated: Vec<OsString> = vec![OsString::from("zedc")];
    if let Some(file) = script {
        delegated.push(OsString::from("run"));
        delegated.push(OsString::from("--dot-assign"));
        if interp {
            delegated.push(OsString::from("--interp"));
        }
        delegated.push(file);
        if !script_args.is_empty() {
            delegated.push(OsString::from("--"));
            delegated.extend(script_args);
        }
    } else {
        delegated.push(OsString::from("repl"));
        delegated.push(OsString::from("--dot-assign"));
        if batch {
            delegated.push(OsString::from("--batch"));
        }
        if json {
            delegated.push(OsString::from("--json"));
        }
    }
    zedc::run_cli_from_args(delegated)
}
