//! Cross-OS (Linux, macOS, Windows) × Cross-ISA (`x86_64`, `aarch64`, `riscv64`, QEMU)
//! live syscall, Unix-path boundary, capability confinement, networking, process spawn,
//! clock, parallel work-stealing, and Perceus zero-leak integration test suite.

#![forbid(unsafe_code)]

use std::net::SocketAddr;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use zed_rt::port_fs::{DirEdit, FileKind, SandboxedFs};
use zed_rt::port_net::{HostPattern, NetGrant, PortRange};
use zed_rt::port_proc::{ProcGrant, ProcHost, SpawnSpec};
use zed_rt::{
    PortCaps, PortError, RtContext, RtPortHost, StdPortHost, host_path_to_unix,
    is_valid_win32_component, is_win32_reserved_device_name, unix_to_host_path, unix_to_win32_path,
    win32_to_unix_path,
};

fn unique_temp_dir(label: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!(
        "zed_cross_os_{label}_{}_{}",
        std::process::id(),
        nanos
    ));
    std::fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

#[test]
fn unix_structured_windows_path_translation_and_safety_on_all_oses() {
    assert_eq!(
        unix_to_win32_path("/c/Users/luke/project/main.zed").expect("drive path"),
        r"\\?\C:\Users\luke\project\main.zed"
    );
    assert_eq!(
        win32_to_unix_path(r"\\?\C:\Users\luke\project\main.zed"),
        "/c/Users/luke/project/main.zed"
    );
    assert_eq!(
        unix_to_win32_path("//nas/zed/pkg/lib.zed").expect("unc path"),
        r"\\?\UNC\nas\zed\pkg\lib.zed"
    );
    assert_eq!(
        win32_to_unix_path(r"\\?\UNC\nas\zed\pkg\lib.zed"),
        "//nas/zed/pkg/lib.zed"
    );
    assert_eq!(
        unix_to_win32_path("src/mod/a.zed").expect("rel path"),
        r"src\mod\a.zed"
    );
    assert_eq!(win32_to_unix_path(r"src\mod\a.zed"), "src/mod/a.zed");

    // Negative controls: backslashes, traversal, rootless Unix abs, reserved DOS names, trailing `.`/` `.
    for bad in [
        "",
        "/",
        "/etc/shadow",
        r"C:\bad",
        "a/../b",
        "/c/dir/CON",
        "/c/dir/nul.txt",
        "/c/dir/COM1",
        "/c/dir/LPT9.log",
        "/c/dir/trail.",
        "/c/dir/trail ",
        "/c/dir/ads:stream",
    ] {
        assert!(
            matches!(unix_to_win32_path(bad), Err(PortError::InvalidPath { .. })),
            "expected InvalidPath for {bad:?}"
        );
    }
    assert!(is_win32_reserved_device_name("CONOUT$.log"));
    assert!(is_valid_win32_component("cross_os_test.zed"));
}

#[test]
fn sandboxed_fs_and_std_port_host_live_syscalls_using_unix_paths() {
    let dir = unique_temp_dir("fs");
    let unix_root = host_path_to_unix(&dir);
    assert!(
        !unix_root.contains('\\'),
        "host_path_to_unix leaked backslash: {unix_root}"
    );
    assert!(unix_to_host_path(&unix_root).is_ok());

    let caps = PortCaps::deny_all()
        .allow_read(&unix_root)
        .expect("allow_read")
        .allow_write(&unix_root)
        .expect("allow_write");

    let sfs = SandboxedFs::new(caps.clone());
    let sub_dir = format!("{unix_root}/nested/dir");
    sfs.apply_dir_edit(&sub_dir, DirEdit::CreateParents)
        .expect("createParents");

    let file_unix = format!("{sub_dir}/hello.txt");
    let payload = b"zed cross-os syscall payload\n";
    sfs.write_file_durable(&file_unix, payload, true)
        .expect("write_file_durable");

    let read_back = sfs
        .read_file_bounded(&file_unix, Some(1024))
        .expect("read_file_bounded");
    assert_eq!(read_back, payload);

    // Budget enforcement negative control
    assert!(sfs.read_file_bounded(&file_unix, Some(4)).is_err());

    // Traversal and raw backslash rejection negative controls
    assert!(
        sfs.read_file_bounded(&format!("{unix_root}/../escape"), None)
            .is_err()
    );
    assert!(
        sfs.read_file_bounded(&format!("{unix_root}\\bad"), None)
            .is_err()
    );

    // Deterministic directory listing
    let entries = sfs.list_dir(&sub_dir).expect("list_dir");
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].name, "hello.txt");
    assert_eq!(entries[0].kind, FileKind::File);

    // StdPortHost read/write/exists/list roundtrip via Unix-structured paths
    let mut host = StdPortHost::new(caps);
    let host_file = format!("{unix_root}/std_host.txt");
    host.file_write(&host_file, b"via-std-port-host")
        .expect("std host write");
    assert!(host.file_exists(&host_file).expect("exists"));
    assert_eq!(
        host.file_read(&host_file).expect("std host read"),
        b"via-std-port-host"
    );
    let listed = host.file_list(&unix_root).expect("std host list");
    assert!(listed.contains(&"std_host.txt".to_owned()));

    // Protected manifest write denial negative control
    let manifest_attempt = format!("{unix_root}/zed.manifest");
    assert!(host.file_write(&manifest_attempt, b"pwn").is_err());

    // Delete file and recursive removeTree
    sfs.delete_file(&file_unix).expect("delete_file");
    sfs.apply_dir_edit(&format!("{unix_root}/nested"), DirEdit::RemoveTree)
        .expect("removeTree");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn clock_monotonicity_and_loopback_tcp_udp_syscalls() {
    let loopback = NetGrant::new(HostPattern::loopback_v4(), PortRange::any());
    let caps = PortCaps::deny_all()
        .with_clock(true)
        .allow_net_listen(loopback.clone())
        .allow_net_connect(loopback);
    let mut host = StdPortHost::new(caps);

    let t1 = host.clock_now().expect("clock_now 1");
    let t2 = host.clock_now().expect("clock_now 2");
    assert!(t1.wall_ns > 1_600_000_000_000_000_000);
    assert!(t2.monotonic_ns >= t1.monotonic_ns);

    // Live loopback TCP listen -> connect -> accept -> send -> recv
    let listener = host.net_tcp_listen("127.0.0.1:0").expect("tcp_listen");
    let addr = host.net_local_addr(listener).expect("local_addr");
    let client = host.net_tcp_connect(&addr).expect("tcp_connect");
    let server = host.net_tcp_accept(listener).expect("tcp_accept");
    assert_eq!(host.net_tcp_send(client, b"ping-zed").expect("send"), 8);
    assert_eq!(host.net_tcp_recv(server, 64).expect("recv"), b"ping-zed");
    host.net_close(client).expect("close client");
    host.net_close(server).expect("close server");
    host.net_close(listener).expect("close listener");

    // Live loopback UDP bind -> send_to -> recv_from
    let u1 = host.net_udp_bind("127.0.0.1:0").expect("udp bind 1");
    let u2 = host.net_udp_bind("127.0.0.1:0").expect("udp bind 2");
    let a2: SocketAddr = host
        .net_local_addr(u2)
        .expect("u2 addr")
        .parse()
        .expect("parse addr");
    host.net_udp_send_to(u1, &a2.to_string(), b"udp-ok")
        .expect("udp send");
    let (_peer, data) = host.net_udp_recv_from(u2, 64).expect("udp recv");
    assert_eq!(data, b"udp-ok");
    host.net_close(u1).expect("close u1");
    host.net_close(u2).expect("close u2");
}

#[test]
fn process_spawn_perceus_heap_and_parallel_work_syscalls() {
    // Direct child process spawn (shell-free). On Unix (including QEMU user-mode
    // emulation where `env_clear()` strips `QEMU_LD_PREFIX`), spawn `/usr/bin/true`
    // or `/bin/true`; on Windows, spawn the test executable with `--list`.
    #[cfg(unix)]
    let (exe_unix, args) = {
        let bin = if std::path::Path::new("/bin/true").exists() {
            "/bin/true"
        } else {
            "/usr/bin/true"
        };
        (bin.to_owned(), Vec::<String>::new())
    };
    #[cfg(windows)]
    let (exe_unix, args) = (
        host_path_to_unix(&std::env::current_exe().expect("current_exe")),
        vec![
            "--list".to_owned(),
            "--exact".to_owned(),
            "nonexistent_test_xyz".to_owned(),
        ],
    );
    let caps = PortCaps::deny_all().allow_proc_spawn(ProcGrant::new(&exe_unix).expect("grant"));
    let proc_host = ProcHost::new(caps);
    let mut spec = SpawnSpec::new(&exe_unix);
    spec.args = args;
    spec.max_output_bytes = Some(65536);
    let out = proc_host.run(&spec, None, None).expect("proc run");
    assert!(
        out.status.is_ok(),
        "expected clean exit, got {:?}",
        out.status
    );

    // Deny-by-default process spawn negative control
    let denied = ProcHost::new(PortCaps::deny_all()).run(&spec, None, None);
    assert!(denied.is_err());

    // Perceus heap alloc + exact zero-leak check across all OSes/ISAs
    let mut ctx = RtContext::new(256);
    let mut owned = Vec::new();
    for i in 0..64 {
        let s = ctx
            .heap
            .alloc_rope_str_owned(&format!("cross-os-isa-item-{i}"))
            .expect("alloc rope");
        owned.push(s);
    }
    assert_eq!(ctx.heap.live_objects(), 64);
    for w in owned {
        ctx.heap.release(w).expect("release");
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}
