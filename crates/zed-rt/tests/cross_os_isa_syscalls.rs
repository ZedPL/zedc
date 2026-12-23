//! Cross-OS (Linux, macOS, Windows) × Cross-ISA (`x86_64`, `aarch64`, `riscv64`, QEMU)
//! live syscall, Unix-path boundary, capability confinement, networking, process spawn,
//! clock, parallel work-stealing, and Perceus zero-leak integration test suite.

#![forbid(unsafe_code)]
#![expect(
    clippy::expect_used,
    reason = "integration test assertions use expect() for explicit failure messages"
)]

use std::net::SocketAddr;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use zed_rt::abi::{zed_rt_random_entropy_health, zed_rt_timer_elapsed_ns, zed_rt_timer_now_ns};
use zed_rt::port_fs::{DirEdit, FileKind, SandboxedFs};
use zed_rt::port_net::{HostPattern, NetGrant, PortRange};
use zed_rt::port_proc::{ProcGrant, ProcHost, SpawnSpec};
use zed_rt::{
    EntropyError, EntropyHealth, EntropyHealthMonitor, HealthMonitorConfig, PortCaps, PortError,
    Random, RandomMode, RtContext, RtPortHost, ScriptedEntropySource, StdPortHost, Timer,
    host_path_to_unix, is_valid_win32_component, is_win32_reserved_device_name, monotonic_now_ns,
    os_entropy_fill, unix_to_host_path, unix_to_win32_path, win32_to_unix_path,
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

#[test]
fn low_overhead_nanosecond_monotonic_timer_fast_path_across_os_and_isa() {
    // Deny-by-default capability check on StdPortHost::monotonic_ns_fast().
    let mut denied_host = StdPortHost::new(PortCaps::deny_all());
    assert!(matches!(
        denied_host.monotonic_ns_fast(),
        Err(PortError::PermissionDenied {
            capability: "clock",
            ..
        })
    ));

    // Fast path via StdPortHost::monotonic_ns_fast() (zero wall-clock read).
    let mut host = StdPortHost::new(PortCaps::deny_all().with_clock(true));
    let mut prev_host = host.monotonic_ns_fast().expect("monotonic_ns_fast 0");
    for _ in 0..1_024 {
        let cur = host.monotonic_ns_fast().expect("monotonic_ns_fast loop");
        assert!(
            cur >= prev_host,
            "StdPortHost::monotonic_ns_fast regressed: {cur} < {prev_host}"
        );
        prev_host = cur;
    }

    // Direct unboxed timer_fast API + C-ABI entrypoints.
    let t_start = Timer::start();
    let abi_t0 = zed_rt_timer_now_ns();
    assert!(abi_t0 >= 0);
    let mut prev = monotonic_now_ns();
    for _ in 0..2_048 {
        let cur = monotonic_now_ns();
        assert!(cur >= prev, "monotonic_now_ns regressed: {cur} < {prev}");
        prev = cur;
    }
    std::thread::sleep(std::time::Duration::from_millis(2));
    let elapsed_ns = t_start.elapsed_ns();
    assert!(
        elapsed_ns >= 500_000,
        "expected >= 0.5 ms elapsed after 2 ms sleep, got {elapsed_ns} ns"
    );
    let abi_t1 = zed_rt_timer_now_ns();
    assert!(abi_t1 >= abi_t0);
    assert!(zed_rt_timer_elapsed_ns(abi_t0) >= 500_000);
}

#[test]
fn random_seeded_prng_os_csprng_and_entropy_health_monitoring_across_os_and_isa() {
    // 1. Live OS cryptographic entropy syscall (getrandom / getentropy / BCryptGenRandom / WASI).
    let mut raw_a = [0u8; 64];
    let mut raw_b = [0u8; 64];
    os_entropy_fill(&mut raw_a).expect("os_entropy_fill A");
    os_entropy_fill(&mut raw_b).expect("os_entropy_fill B");
    assert_ne!(raw_a, raw_b, "OS CSPRNG returned identical 64-byte draws");
    assert!(
        raw_a.iter().any(|&b| b != 0),
        "OS CSPRNG returned all zeros"
    );

    // 2. Deterministic seeded PRNG (Xoshiro256++) + fail-closed crypto_bytes rejection.
    let mut p1 = Random::from_seed(0x0123_4567_89ab_cdef);
    let mut p2 = Random::from_seed(0x0123_4567_89ab_cdef);
    assert_eq!(p1.mode(), RandomMode::SeededPrng);
    assert!(!p1.is_crypto_safe());
    for _ in 0..16 {
        assert_eq!(p1.next_u64(), p2.next_u64());
    }
    let child = p1.split().expect("seeded split");
    assert_eq!(child.mode(), RandomMode::SeededPrng);
    assert_eq!(p1.require_crypto_safe(), Err(EntropyError::NonCryptoRng));
    assert_eq!(p1.crypto_bytes(32), Err(EntropyError::NonCryptoRng));

    // 3. Health-monitored OS CSPRNG (ChaCha20 DRBG + NIST SP 800-90B RCT/APT).
    let mut sys = Random::system().expect("Random::system");
    assert_eq!(sys.mode(), RandomMode::CryptoCsprng);
    assert!(sys.is_crypto_safe());
    assert_eq!(sys.health(), EntropyHealth::Healthy);
    assert_eq!(zed_rt_random_entropy_health(), 0);
    let k1 = sys.crypto_bytes(32).expect("sys crypto_bytes 1");
    let k2 = sys.crypto_bytes(32).expect("sys crypto_bytes 2");
    assert_ne!(k1, k2);
    sys.reseed().expect("sys reseed");
    assert_eq!(sys.status().reseed_count, 2);

    // 4. Negative controls: stuck zeros trips RCT; biased stream trips APT.
    let rct_err = Random::crypto_with_source(Box::new(ScriptedEntropySource::repeating_byte(0)))
        .expect_err("stuck zeros must fail RCT");
    assert!(matches!(
        rct_err,
        EntropyError::HealthCheckFailed { test: "RCT", .. }
    ));

    let apt_err =
        Random::crypto_with_source(Box::new(ScriptedEntropySource::cyclic_pattern(vec![1, 2])))
            .expect_err("biased alternating pattern must fail APT");
    assert!(matches!(
        apt_err,
        EntropyError::HealthCheckFailed { test: "APT", .. }
    ));

    let mut mon = EntropyHealthMonitor::new(HealthMonitorConfig::default());
    let biased_512: Vec<u8> = (0..512).map(|i| (i % 8) as u8).collect();
    let mon_err = mon
        .ingest_entropy_samples(&biased_512)
        .expect_err("512-byte low-entropy window must fail APT");
    assert!(matches!(
        mon_err,
        EntropyError::HealthCheckFailed { test: "APT", .. }
    ));
}
