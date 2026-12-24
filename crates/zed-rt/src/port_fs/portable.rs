//! Portable non-Linux (macOS & Windows) confined filesystem backend for
//! [`super::SandboxedFs`] (`#![forbid(unsafe_code)]`).
//!
//! Enforces startup-pinned grant containment, component-wise symlink/reparse-point
//! refusal, Win32 component validation on Windows, bounded reads, and durable writes
//! without requiring Linux `openat2`/`statx` syscalls.

#![forbid(unsafe_code)]

use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

use crate::port_cap::grants_contain_canonical;
use crate::port_types::{IoReason, retry_on_eintr};
#[cfg(windows)]
use crate::win_path::is_valid_win32_component;

use super::types::{DirEdit, DirEntry, FileKind, FsError, map_io_err, validate_entry_name};

fn check_platform_component(comp: &str, op: &'static str, norm: &str) -> Result<(), FsError> {
    validate_entry_name(comp)?;
    #[cfg(windows)]
    if !is_valid_win32_component(comp) {
        return Err(FsError::bad_name(
            op,
            norm,
            "path component violates Win32 naming rules",
        ));
    }
    #[cfg(not(windows))]
    let _ = (op, norm);
    Ok(())
}

fn verify_root_confined(
    root: &Path,
    all_canons: &[PathBuf],
    op: &'static str,
    norm: &str,
) -> Result<PathBuf, FsError> {
    let meta = fs::symlink_metadata(root).map_err(|e| map_io_err(op, norm, &e))?;
    if meta.file_type().is_symlink() {
        return Err(FsError::PermissionDenied {
            capability: op,
            target: norm.to_owned(),
        });
    }
    let canon = fs::canonicalize(root).map_err(|e| map_io_err(op, norm, &e))?;
    if !grants_contain_canonical(all_canons, &canon) {
        return Err(FsError::PermissionDenied {
            capability: op,
            target: norm.to_owned(),
        });
    }
    Ok(canon)
}

fn walk_confined_dir(
    root: &Path,
    comps: &[String],
    all_canons: &[PathBuf],
    op: &'static str,
    norm: &str,
) -> Result<PathBuf, FsError> {
    let mut cur = verify_root_confined(root, all_canons, op, norm)?;
    for comp in comps {
        check_platform_component(comp, op, norm)?;
        cur.push(comp);
        let meta = fs::symlink_metadata(&cur).map_err(|e| map_io_err(op, norm, &e))?;
        if meta.file_type().is_symlink() {
            return Err(FsError::PermissionDenied {
                capability: op,
                target: norm.to_owned(),
            });
        }
        if !meta.is_dir() {
            return Err(FsError::Io {
                op,
                path: norm.to_owned(),
                reason: IoReason::NotADirectory,
                text: "path component is not a directory".to_owned(),
            });
        }
    }
    let canon = fs::canonicalize(&cur).map_err(|e| map_io_err(op, norm, &e))?;
    if !grants_contain_canonical(all_canons, &canon) {
        return Err(FsError::PermissionDenied {
            capability: op,
            target: norm.to_owned(),
        });
    }
    Ok(canon)
}

fn split_leaf<'a>(
    rel: &'a [String],
    op: &'static str,
    norm: &str,
) -> Result<(&'a str, &'a [String]), FsError> {
    let Some((leaf, parents)) = rel.split_last() else {
        return Err(FsError::PermissionDenied {
            capability: op,
            target: norm.to_owned(),
        });
    };
    check_platform_component(leaf, op, norm)?;
    Ok((leaf.as_str(), parents))
}

fn classify_kind(ft: fs::FileType) -> FileKind {
    if ft.is_symlink() {
        FileKind::Link
    } else if ft.is_file() {
        FileKind::File
    } else if ft.is_dir() {
        FileKind::Dir
    } else {
        FileKind::Other
    }
}

pub(super) fn list_dir_bounded(
    root: &Path,
    rel: &[String],
    all_canons: &[PathBuf],
    norm: &str,
    max_entries: Option<usize>,
) -> Result<Vec<DirEntry>, FsError> {
    let dir = walk_confined_dir(root, rel, all_canons, "fs.dir", norm)?;
    let rd = fs::read_dir(&dir).map_err(|e| map_io_err("fs.dir", norm, &e))?;
    let mut out = Vec::new();
    for entry_res in rd {
        let entry = entry_res.map_err(|e| map_io_err("fs.dir", norm, &e))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if name == "." || name == ".." {
            continue;
        }
        if let Some(limit) = max_entries
            && out.len() >= limit
        {
            return Err(FsError::BudgetExceeded {
                bytes: out.len() + 1,
                limit,
            });
        }
        let ft = entry
            .file_type()
            .map_err(|e| map_io_err("fs.dir", norm, &e))?;
        out.push(DirEntry {
            name,
            kind: classify_kind(ft),
        });
    }
    out.sort();
    Ok(out)
}

pub(super) fn apply_dir_edit(
    root: &Path,
    rel: &[String],
    all_canons: &[PathBuf],
    norm: &str,
    edit: DirEdit,
) -> Result<(), FsError> {
    let op = match edit {
        DirEdit::Create => "fs.dir.create",
        DirEdit::CreateParents => "fs.dir.createParents",
        DirEdit::Remove => "fs.dir.remove",
        DirEdit::RemoveTree => "fs.dir.removeTree",
    };
    let (leaf, parents) = split_leaf(rel, op, norm)?;
    match edit {
        DirEdit::CreateParents => {
            let mut cur = verify_root_confined(root, all_canons, op, norm)?;
            for comp in rel {
                check_platform_component(comp, op, norm)?;
                cur.push(comp);
                match fs::symlink_metadata(&cur) {
                    Ok(meta) => {
                        if meta.file_type().is_symlink() {
                            return Err(FsError::PermissionDenied {
                                capability: op,
                                target: norm.to_owned(),
                            });
                        }
                        if !meta.is_dir() {
                            return Err(FsError::Io {
                                op,
                                path: norm.to_owned(),
                                reason: IoReason::NotADirectory,
                                text: "existing path component is not a directory".to_owned(),
                            });
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {
                        fs::create_dir(&cur).map_err(|err| map_io_err(op, norm, &err))?;
                    }
                    Err(e) => return Err(map_io_err(op, norm, &e)),
                }
            }
            Ok(())
        }
        DirEdit::Create => {
            let parent = walk_confined_dir(root, parents, all_canons, op, norm)?;
            fs::create_dir(parent.join(leaf)).map_err(|e| map_io_err(op, norm, &e))
        }
        DirEdit::Remove => {
            let parent = walk_confined_dir(root, parents, all_canons, op, norm)?;
            let target = parent.join(leaf);
            let meta = fs::symlink_metadata(&target).map_err(|e| map_io_err(op, norm, &e))?;
            if meta.file_type().is_symlink() {
                return Err(FsError::PermissionDenied {
                    capability: op,
                    target: norm.to_owned(),
                });
            }
            if !meta.is_dir() {
                return Err(FsError::Io {
                    op,
                    path: norm.to_owned(),
                    reason: IoReason::NotADirectory,
                    text: "target is not a directory".to_owned(),
                });
            }
            fs::remove_dir(&target).map_err(|e| map_io_err(op, norm, &e))
        }
        DirEdit::RemoveTree => {
            let parent = walk_confined_dir(root, parents, all_canons, op, norm)?;
            let target = parent.join(leaf);
            remove_tree_no_follow(&target, norm)
        }
    }
}

fn remove_tree_no_follow(path: &Path, norm: &str) -> Result<(), FsError> {
    let op = "fs.dir.removeTree";
    let meta = fs::symlink_metadata(path).map_err(|e| map_io_err(op, norm, &e))?;
    if meta.file_type().is_symlink() {
        return Err(FsError::PermissionDenied {
            capability: op,
            target: norm.to_owned(),
        });
    }
    if !meta.is_dir() {
        return Err(FsError::Io {
            op,
            path: norm.to_owned(),
            reason: IoReason::NotADirectory,
            text: "target is not a directory".to_owned(),
        });
    }
    let mut stack = vec![(path.to_path_buf(), false)];
    while let Some((cur, expanded)) = stack.pop() {
        if expanded {
            fs::remove_dir(&cur).map_err(|e| map_io_err(op, norm, &e))?;
            continue;
        }
        stack.push((cur.clone(), true));
        for entry_res in fs::read_dir(&cur).map_err(|e| map_io_err(op, norm, &e))? {
            let entry = entry_res.map_err(|e| map_io_err(op, norm, &e))?;
            let p = entry.path();
            let ft = entry.file_type().map_err(|e| map_io_err(op, norm, &e))?;
            if ft.is_symlink() || !ft.is_dir() {
                fs::remove_file(&p).map_err(|e| map_io_err(op, norm, &e))?;
            } else {
                stack.push((p, false));
            }
        }
    }
    Ok(())
}

pub(super) fn read_file_bounded(
    root: &Path,
    rel: &[String],
    all_canons: &[PathBuf],
    norm: &str,
    max_bytes: Option<usize>,
) -> Result<Vec<u8>, FsError> {
    let (leaf, parents) = split_leaf(rel, "fs.read", norm)?;
    let parent = walk_confined_dir(root, parents, all_canons, "fs.read", norm)?;
    let target = parent.join(leaf);
    let meta = fs::symlink_metadata(&target).map_err(|e| map_io_err("fs.read", norm, &e))?;
    if meta.file_type().is_symlink() {
        return Err(FsError::PermissionDenied {
            capability: "fs.read",
            target: norm.to_owned(),
        });
    }
    if !meta.is_file() {
        return Err(FsError::Io {
            op: "fs.read",
            path: norm.to_owned(),
            reason: IoReason::NotAFile,
            text: "target is not a regular file".to_owned(),
        });
    }
    if let Some(limit) = max_bytes
        && meta.len() > limit as u64
    {
        return Err(FsError::BudgetExceeded {
            bytes: usize::try_from(meta.len()).unwrap_or(usize::MAX),
            limit,
        });
    }
    let mut file = File::open(&target).map_err(|e| map_io_err("fs.read", norm, &e))?;
    let mut buf = Vec::new();
    let res = match max_bytes {
        Some(limit) => Read::by_ref(&mut file)
            .take((limit as u64).saturating_add(1))
            .read_to_end(&mut buf),
        None => file.read_to_end(&mut buf),
    };
    res.map_err(|e| map_io_err("fs.read", norm, &e))?;
    if let Some(limit) = max_bytes
        && buf.len() > limit
    {
        return Err(FsError::BudgetExceeded {
            bytes: buf.len(),
            limit,
        });
    }
    Ok(buf)
}

pub(super) fn write_file_durable(
    root: &Path,
    rel: &[String],
    all_canons: &[PathBuf],
    norm: &str,
    bytes: &[u8],
    sync_parent: bool,
) -> Result<(), FsError> {
    let (leaf, parents) = split_leaf(rel, "fs.write", norm)?;
    let parent = walk_confined_dir(root, parents, all_canons, "fs.write", norm)?;
    let target = parent.join(leaf);
    if let Ok(meta) = fs::symlink_metadata(&target)
        && meta.file_type().is_symlink()
    {
        return Err(FsError::PermissionDenied {
            capability: "fs.write",
            target: norm.to_owned(),
        });
    }
    let mut opts = OpenOptions::new();
    opts.write(true).create(true).truncate(true);
    #[cfg(target_os = "macos")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(0x0100); // O_NOFOLLOW on Darwin
    }
    let mut file = opts
        .open(&target)
        .map_err(|e| map_io_err("fs.write", norm, &e))?;
    retry_on_eintr(|| file.write_all(bytes))
        .and_then(|()| retry_on_eintr(|| file.flush()))
        .and_then(|()| retry_on_eintr(|| file.sync_data()))
        .map_err(|e| map_io_err("fs.write", norm, &e))?;
    drop(file);
    #[cfg(not(windows))]
    if sync_parent && let Ok(dir_file) = File::open(&parent) {
        let _ = dir_file.sync_all();
    }
    #[cfg(windows)]
    let _ = sync_parent;
    Ok(())
}

pub(super) fn delete_file(
    root: &Path,
    rel: &[String],
    all_canons: &[PathBuf],
    norm: &str,
) -> Result<(), FsError> {
    let (leaf, parents) = split_leaf(rel, "fs.delete", norm)?;
    let parent = walk_confined_dir(root, parents, all_canons, "fs.delete", norm)?;
    let target = parent.join(leaf);
    let meta = fs::symlink_metadata(&target).map_err(|e| map_io_err("fs.delete", norm, &e))?;
    if meta.is_dir() && !meta.file_type().is_symlink() {
        return Err(FsError::Io {
            op: "fs.delete",
            path: norm.to_owned(),
            reason: IoReason::NotAFile,
            text: "cannot delete directory with file #delete".to_owned(),
        });
    }
    fs::remove_file(&target).map_err(|e| map_io_err("fs.delete", norm, &e))
}
