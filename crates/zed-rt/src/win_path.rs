//! Bidirectional Unix-structured ↔ Win32 host path translation and Win32
//! component validation (`#![forbid(unsafe_code)]`).
//!
//! All Zed paths are strictly Unix-structured (`/` separators, never raw `\`):
//! - Drive-rooted Windows paths: `/c/Users/luke/app.zed` ↔ `\\?\C:\Users\luke\app.zed`
//! - UNC network shares: `//server/share/dir/a.zed` ↔ `\\?\UNC\server\share\dir\a.zed`
//! - Relative paths: `src/main.zed` ↔ `src\main.zed`
//!
//! Every Win32 component is checked against `< > : " / \ | ? *`, C0/DEL control bytes,
//! trailing `.` or space (CVE-2024-43402), and reserved DOS device names (`CON`, `PRN`,
//! `AUX`, `NUL`, `COM0..9`, `LPT0..9`, `COM¹²³`, `LPT¹²³`, `CONIN$`, `CONOUT$`).

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};

use crate::port_cap::{PortError, normalize_port_path};

/// Returns `true` iff `seg` names a reserved Win32 DOS device (case-insensitive).
///
/// Strips everything from the first `.` onward and trims trailing ASCII spaces before
/// matching, matching Win32 `RtlIsDosDeviceName_U` semantics (`"nul.txt"`, `"Com1"`,
/// `"LPT9.log"`, `"COM\u{B9}"`, `"CONIN$"`, `"conout$.txt"`, `"con .txt"`).
#[must_use]
pub fn is_win32_reserved_device_name(seg: &str) -> bool {
    let before_dot = seg.split('.').next().unwrap_or(seg);
    let stem = before_dot.trim_end_matches(' ');
    let b = stem.as_bytes();
    let n = b.len();
    if !(3..=7).contains(&n) {
        return false;
    }
    let lo = |i: usize| b[i].to_ascii_lowercase();
    let is_com_lpt = |b0: u8, b1: u8, b2: u8| {
        (b0 == b'c' && b1 == b'o' && b2 == b'm') || (b0 == b'l' && b1 == b'p' && b2 == b't')
    };
    let (b0, b1, b2) = (lo(0), lo(1), lo(2));
    match n {
        3 => {
            (b0 == b'c' && b1 == b'o' && b2 == b'n')
                || (b0 == b'p' && b1 == b'r' && b2 == b'n')
                || (b0 == b'a' && b1 == b'u' && b2 == b'x')
                || (b0 == b'n' && b1 == b'u' && b2 == b'l')
        }
        4 => is_com_lpt(b0, b1, b2) && b[3].is_ascii_digit(),
        // UTF-8 superscript digits `¹ ² ³` (`U+00B9`, `U+00B2`, `U+00B3`): `0xC2` + `0xB9`/`0xB2`/`0xB3`.
        5 => is_com_lpt(b0, b1, b2) && b[3] == 0xC2 && matches!(b[4], 0xB9 | 0xB2 | 0xB3),
        6 => {
            b0 == b'c' && b1 == b'o' && b2 == b'n' && lo(3) == b'i' && lo(4) == b'n' && b[5] == b'$'
        }
        7 => {
            b0 == b'c'
                && b1 == b'o'
                && b2 == b'n'
                && lo(3) == b'o'
                && lo(4) == b'u'
                && lo(5) == b't'
                && b[6] == b'$'
        }
        _ => false,
    }
}

/// Validates a single path segment against Win32 file-naming rules.
#[must_use]
pub fn is_valid_win32_component(seg: &str) -> bool {
    if seg.is_empty() || seg == "." || seg == ".." {
        return false;
    }
    let bytes = seg.as_bytes();
    if matches!(bytes[bytes.len() - 1], b'.' | b' ') {
        return false;
    }
    for &b in bytes {
        if b < 0x20
            || b == 0x7F
            || matches!(
                b,
                b'<' | b'>' | b':' | b'"' | b'/' | b'\\' | b'|' | b'?' | b'*'
            )
        {
            return false;
        }
    }
    !is_win32_reserved_device_name(seg)
}

/// Translates a Unix-structured Zed path into a Win32 extended-length or relative path.
///
/// - `//server/share[/a/b]` -> `\\?\UNC\server\share[\a\b]`
/// - `/<drive>[/a/b]` (ASCII drive letter) -> `\\?\<DRIVE>:\[a\b]`
/// - `a/b/c` -> `a\b\c` (and `.` -> `.`)
///
/// Rejects empty strings, NUL bytes, raw `\`, `..` traversal, rootless Unix absolute
/// paths lacking a drive letter (`/etc/passwd`, `/`), and invalid Win32 components.
pub fn unix_to_win32_path(unix: &str) -> Result<String, PortError> {
    let invalid = || PortError::InvalidPath {
        path: unix.to_owned(),
    };
    if unix.is_empty() || unix.contains('\0') || unix.contains('\\') {
        return Err(invalid());
    }
    // UNC network share: `//server/share[/rest...]`, excluding `///...`.
    if let Some(after_unc) = unix.strip_prefix("//")
        && !after_unc.starts_with('/')
    {
        let mut parts = Vec::new();
        for seg in after_unc.split('/') {
            if seg.is_empty() || seg == "." {
                continue;
            }
            if !is_valid_win32_component(seg) {
                return Err(invalid());
            }
            parts.push(seg);
        }
        if parts.len() < 2 {
            return Err(invalid());
        }
        return Ok(format!(r"\\?\UNC\{}", parts.join("\\")));
    }
    let mut parts = Vec::new();
    for seg in unix.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            return Err(invalid());
        }
        parts.push(seg);
    }
    if unix.starts_with('/') {
        let Some((first, rest)) = parts.split_first() else {
            return Err(invalid());
        };
        let fb = first.as_bytes();
        if fb.len() != 1 || !fb[0].is_ascii_alphabetic() {
            return Err(invalid());
        }
        let drive = (fb[0] as char).to_ascii_uppercase();
        for &seg in rest {
            if !is_valid_win32_component(seg) {
                return Err(invalid());
            }
        }
        if rest.is_empty() {
            Ok(format!(r"\\?\{drive}:\"))
        } else {
            Ok(format!(r"\\?\{drive}:\{}", rest.join("\\")))
        }
    } else if parts.is_empty() {
        Ok(".".to_owned())
    } else {
        for &seg in &parts {
            if !is_valid_win32_component(seg) {
                return Err(invalid());
            }
        }
        Ok(parts.join("\\"))
    }
}

/// Translates a native Win32 path (`\\?\C:\...`, `C:\...`, `\\?\UNC\srv\sh\...`, `\\srv\sh\...`,
/// or relative `a\b`) into a canonical Unix-structured Zed path (`/c/...`, `//srv/sh/...`, `a/b`).
#[must_use]
pub fn win32_to_unix_path(win: &str) -> String {
    if let Some(unc) = win
        .strip_prefix(r"\\?\UNC\")
        .or_else(|| win.strip_prefix(r"\\.\UNC\"))
        .or_else(|| win.strip_prefix(r"\\?\unc\"))
        .or_else(|| win.strip_prefix(r"\\.\unc\"))
    {
        let tail = unc.replace('\\', "/");
        let trimmed = tail.trim_end_matches('/');
        return format!("//{trimmed}");
    }
    let stripped = win
        .strip_prefix(r"\\?\")
        .or_else(|| win.strip_prefix(r"\\.\"))
        .unwrap_or(win);
    if let Some(unc) = stripped.strip_prefix(r"\\") {
        let tail = unc.replace('\\', "/");
        let trimmed = tail.trim_end_matches('/');
        return format!("//{trimmed}");
    }
    let bs = stripped.as_bytes();
    if bs.len() >= 2 && bs[0].is_ascii_alphabetic() && bs[1] == b':' {
        let drive = (bs[0] as char).to_ascii_lowercase();
        let rest = stripped[2..].replace('\\', "/");
        let trimmed = rest.trim_matches('/');
        if trimmed.is_empty() {
            return format!("/{drive}");
        }
        return format!("/{drive}/{trimmed}");
    }
    let norm = stripped.replace('\\', "/");
    if norm.len() > 1 {
        norm.trim_end_matches('/').to_owned()
    } else {
        norm
    }
}

/// Translates a Zed Unix-structured path into the active host OS's [`PathBuf`].
///
/// On Windows, translates `/c/...` -> `\\?\C:\...`, `//srv/sh/...` -> `\\?\UNC\srv\sh\...`,
/// and relative `a/b` -> `a\b`. On Unix/macOS, normalizes the POSIX path directly.
pub fn unix_to_host_path(unix: &str) -> Result<PathBuf, PortError> {
    #[cfg(windows)]
    {
        unix_to_win32_path(unix).map(PathBuf::from)
    }
    #[cfg(not(windows))]
    {
        normalize_port_path(unix).map(PathBuf::from)
    }
}

/// Converts a host OS [`Path`] back into a canonical Unix-structured Zed path string.
#[must_use]
pub fn host_path_to_unix(path: &Path) -> String {
    let raw = path.to_string_lossy();
    #[cfg(windows)]
    {
        win32_to_unix_path(&raw)
    }
    #[cfg(not(windows))]
    {
        raw.into_owned()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unix_to_win32_and_back_roundtrip() {
        assert_eq!(
            unix_to_win32_path("/c/Users/luke/proj/main.zed").unwrap(),
            r"\\?\C:\Users\luke\proj\main.zed"
        );
        assert_eq!(
            win32_to_unix_path(r"\\?\C:\Users\luke\proj\main.zed"),
            "/c/Users/luke/proj/main.zed"
        );
        assert_eq!(unix_to_win32_path("/d").unwrap(), r"\\?\D:\");
        assert_eq!(win32_to_unix_path(r"\\?\D:\"), "/d");
        assert_eq!(win32_to_unix_path(r"D:\"), "/d");
        assert_eq!(win32_to_unix_path("C:/work/a.zed"), "/c/work/a.zed");
        assert_eq!(
            unix_to_win32_path("//filesrv/share/team/a.zed").unwrap(),
            r"\\?\UNC\filesrv\share\team\a.zed"
        );
        assert_eq!(
            win32_to_unix_path(r"\\?\UNC\filesrv\share\team\a.zed"),
            "//filesrv/share/team/a.zed"
        );
        assert_eq!(
            win32_to_unix_path(r"\\filesrv\share\team\a.zed"),
            "//filesrv/share/team/a.zed"
        );
        assert_eq!(unix_to_win32_path("src/main.zed").unwrap(), r"src\main.zed");
        assert_eq!(win32_to_unix_path(r"src\main.zed"), "src/main.zed");
        assert_eq!(unix_to_win32_path(".").unwrap(), ".");
        assert_eq!(win32_to_unix_path("/"), "/");
    }

    #[test]
    fn unix_to_win32_rejects_traversal_backslashes_and_win32_hazards() {
        for bad in [
            "",
            "/",
            "/etc/passwd",
            "/1/foo",
            "//onlyserver",
            r"C:\raw\backslash",
            "a/../b",
            "a/\0b",
            "/c/ok/CON",
            "/c/ok/nul.txt",
            "/c/ok/Com1",
            "/c/ok/LPT9.log",
            "/c/ok/COM\u{B9}",
            "/c/ok/CONIN$",
            "/c/ok/conout$.txt",
            "/c/ok/trail.",
            "/c/ok/trail ",
            "/c/ok/bad:ads",
            "/c/ok/bad|pipe",
            "/c/ok/bad\nctrl",
            "//srv/sh/CON",
            "rel/NUL",
        ] {
            assert!(
                unix_to_win32_path(bad).is_err(),
                "expected rejection for `{bad:?}`"
            );
        }
        assert!(is_valid_win32_component("CONSOLE"));
        assert!(is_valid_win32_component("COM10"));
        assert!(!is_win32_reserved_device_name("ab"));
        assert!(!is_win32_reserved_device_name("longdevice"));
        assert!(unix_to_host_path("a/b").is_ok());
        assert_eq!(host_path_to_unix(Path::new("a/b")), "a/b");
    }
}
