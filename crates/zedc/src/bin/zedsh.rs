//! Standalone `zedsh` interactive & scripting shell binary (`design/06-05 §5.2`).
//!
//! Satisfies the non-interactive proxy invariant:
//! - `zedsh -c '<code...>'` -> evaluates Zed shell snippet directly
//! - `zedsh <script.zed> [args...]` -> proxies directly to `zedc run --dot-assign`
//! - `zedsh` (or `-l`/`--login`/`-i`) -> launches the interactive Zed REPL/shell session

#![forbid(unsafe_code)]

use std::ffi::OsString;
use std::process::ExitCode;

fn print_help() {
    println!(
        "zedsh {} — Zed interactive and scripting shell\n\
         \n\
         Usage:\n\
         \x20 zedsh [OPTIONS]                  Start interactive Zed shell\n\
         \x20 zedsh -c <CODE>                  Execute inline Zed code non-interactively\n\
         \x20 zedsh [OPTIONS] <SCRIPT> [ARGS]  Execute a .zed script (shebang-compatible)\n\
         \n\
         Options:\n\
         \x20 -c <CODE>       Execute inline Zed command/script and exit\n\
         \x20 -i              Force interactive shell session\n\
         \x20 -l, --login     Act as a login shell (accepted for /etc/shells compatibility)\n\
         \x20 --interp        Execute using the pure interpreter instead of JIT\n\
         \x20 --json          Emit structured JSON output\n\
         \x20 -h, --help      Print this help message\n\
         \x20 -V, --version   Print version information",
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
    let mut json = false;
    let mut cmd_code: Option<String> = None;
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
                println!("zedsh {}", env!("CARGO_PKG_VERSION"));
                return ExitCode::SUCCESS;
            }
            "-l" | "--login" | "-i" => {}
            "--interp" => interp = true,
            "--json" => json = true,
            "-c" => {
                let Some(code) = raw.get(i + 1) else {
                    eprintln!("Error: `zedsh -c` requires a command string");
                    return ExitCode::from(2);
                };
                cmd_code = Some(code.to_string_lossy().into_owned());
                i += 1;
            }
            "--" => {
                if let Some(next) = raw.get(i + 1) {
                    script = Some(next.clone());
                    script_args.extend(raw[i + 2..].iter().cloned());
                }
                break;
            }
            _ => script = Some(arg.clone()),
        }
        i += 1;
    }

    if let Some(code) = cmd_code {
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
        if json {
            delegated.push(OsString::from("--json"));
        }
    }
    zedc::run_cli_from_args(delegated)
}
