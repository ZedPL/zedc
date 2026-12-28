/* Minimal standalone C99 runtime shim for self-compiled Zed `stage2`/`stage3` executables.
 * Zero Rust runtime, zero Cranelift, zero GC, zero stack scanning, zero non-determinism.
 * Provides: exact deterministic Perceus reference counting + `rc == 1` in-place reuse
 * (`g_s1_live_objects == 0` on clean exit), persistent 8-way vector trie (`[T]`),
 * persistent AVL tree (`Map`/`Set`), inline UTF-8 strings & `Bytes`, and portable POSIX/Win32 I/O. */
#if defined(_MSC_VER) && !defined(_CRT_SECURE_NO_WARNINGS)
#define _CRT_SECURE_NO_WARNINGS
#endif
#if !defined(_WIN32)
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#endif

#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#include <direct.h>
#include <fcntl.h>
#include <io.h>
#include <malloc.h>
#include <sys/stat.h>
#else
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
#if !defined(__wasm__)
#include <dlfcn.h>
#include <sys/mman.h>
#include <sys/wait.h>
#endif
#if defined(__APPLE__)
#include <mach-o/dyld.h>
#include <mach/mach.h>
#include <mach/mach_vm.h>
#endif
#ifdef __linux__
#include <linux/perf_event.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
extern long syscall(long number, ...);
#endif
#endif

/* --- 0. Cross-Compiler & Cross-OS Portability Macros (GCC, Clang, MinGW, MSVC) --- */
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#define S1_X86_64_GNU_ASM 1
#else
#define S1_X86_64_GNU_ASM 0
#endif

#if defined(_MSC_VER) && !defined(__clang__) && !defined(__GNUC__)
#include <intrin.h>
#define S1_INLINE   static __forceinline
#define S1_NOINLINE __declspec(noinline)
#define S1_LITTLE_ENDIAN 1
#ifndef __builtin_expect
#define __builtin_expect(expr, val) (expr)
#endif
#ifndef __builtin_trap
#define __builtin_trap() (__debugbreak(), abort())
#endif
static __forceinline int s1_msvc_ctz32(unsigned int x) {
    unsigned long idx = 0ul;
    return _BitScanForward(&idx, (unsigned long)x) ? (int)idx : 32;
}
static __forceinline int s1_msvc_ctz64(unsigned long long x) {
    unsigned long idx = 0ul;
    return _BitScanForward64(&idx, x) ? (int)idx : 64;
}
static __forceinline int s1_msvc_clz32(unsigned int x) {
    unsigned long idx = 0ul;
    return _BitScanReverse(&idx, (unsigned long)x) ? (int)(31ul - idx) : 32;
}
static __forceinline int s1_msvc_clz64(unsigned long long x) {
    unsigned long idx = 0ul;
    return _BitScanReverse64(&idx, x) ? (int)(63ul - idx) : 64;
}
static __forceinline int s1_msvc_popcnt32(unsigned int x) {
    x = x - ((x >> 1) & 0x55555555u);
    x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
    return (int)((((x + (x >> 4)) & 0x0F0F0F0Fu) * 0x01010101u) >> 24);
}
static __forceinline int s1_msvc_popcnt64(unsigned long long x) {
    x = x - ((x >> 1) & 0x5555555555555555ULL);
    x = (x & 0x3333333333333333ULL) + ((x >> 2) & 0x3333333333333333ULL);
    return (int)((((x + (x >> 4)) & 0x0F0F0F0F0F0F0F0FULL) * 0x0101010101010101ULL) >> 56);
}
static __forceinline int s1_msvc_add_ovf_i64(int64_t a, int64_t b, int64_t *r) {
    uint64_t ur = (uint64_t)a + (uint64_t)b;
    *r = (int64_t)ur;
    return ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) ? 1 : 0;
}
static __forceinline int s1_msvc_sub_ovf_i64(int64_t a, int64_t b, int64_t *r) {
    uint64_t ur = (uint64_t)a - (uint64_t)b;
    *r = (int64_t)ur;
    return ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) ? 1 : 0;
}
static __forceinline int s1_msvc_mul_ovf_i64(int64_t a, int64_t b, int64_t *r) {
    uint64_t ua = a < 0 ? (uint64_t)0 - (uint64_t)a : (uint64_t)a;
    uint64_t ub = b < 0 ? (uint64_t)0 - (uint64_t)b : (uint64_t)b;
    uint64_t hi = 0ULL, lo = 0ULL;
#if defined(_M_X64)
    lo = _umul128(ua, ub, &hi);
#elif defined(_M_ARM64)
    lo = ua * ub;
    hi = __umulh(ua, ub);
#else
    uint64_t a0 = ua & 0xFFFFFFFFULL, a1 = ua >> 32;
    uint64_t b0 = ub & 0xFFFFFFFFULL, b1 = ub >> 32;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    lo = (p00 & 0xFFFFFFFFULL) | (mid << 32);
    hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
#endif
    int neg = (a < 0) ^ (b < 0);
    uint64_t ur = neg ? ((uint64_t)0 - lo) : lo;
    *r = (int64_t)ur;
    if (a == 0 || b == 0) return 0;
    if (hi != 0ULL) return 1;
    return neg ? (lo > ((uint64_t)INT64_MAX + 1ULL)) : (lo > (uint64_t)INT64_MAX);
}
#define __builtin_ctz(x)                s1_msvc_ctz32((unsigned int)(x))
#define __builtin_ctzll(x)              s1_msvc_ctz64((unsigned long long)(x))
#define __builtin_clz(x)                s1_msvc_clz32((unsigned int)(x))
#define __builtin_clzll(x)              s1_msvc_clz64((unsigned long long)(x))
#define __builtin_popcount(x)           s1_msvc_popcnt32((unsigned int)(x))
#define __builtin_popcountll(x)         s1_msvc_popcnt64((unsigned long long)(x))
#define __builtin_bswap32(x)            _byteswap_ulong((unsigned long)(x))
#define __builtin_bswap64(x)            _byteswap_uint64((unsigned long long)(x))
#define __builtin_add_overflow(a, b, r) s1_msvc_add_ovf_i64((a), (b), (r))
#define __builtin_sub_overflow(a, b, r) s1_msvc_sub_ovf_i64((a), (b), (r))
#define __builtin_mul_overflow(a, b, r) s1_msvc_mul_ovf_i64((a), (b), (r))
#else
#define S1_INLINE   static inline __attribute__((always_inline))
#define S1_NOINLINE __attribute__((noinline))
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#define S1_LITTLE_ENDIAN 1
#else
#define S1_LITTLE_ENDIAN 0
#endif
#endif

/* Bit-exact IEEE-754 special double constants (zero <math.h>, zero -lm, zero MSVC C2124). */
S1_INLINE double s1_f64_pos_inf(void) {
    uint64_t u = 0x7FF0000000000000ULL;
    double d;
    memcpy(&d, &u, sizeof(d));
    return d;
}
S1_INLINE double s1_f64_neg_inf(void) {
    uint64_t u = 0xFFF0000000000000ULL;
    double d;
    memcpy(&d, &u, sizeof(d));
    return d;
}
S1_INLINE double s1_f64_qnan(void) {
    uint64_t u = 0x7FF8000000000000ULL;
    double d;
    memcpy(&d, &u, sizeof(d));
    return d;
}

/* Portable low-level binary OS I/O layer (Windows always uses _O_BINARY to prevent
 * \n <-> \r\n corruption and 0x1A Ctrl-Z truncation). */
#if defined(_WIN32)
static wchar_t *s1_win32_utf8_to_wide(const char *s, wchar_t *stk, size_t stk_cap) {
    if (s == NULL) return NULL;
    int need = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, -1, NULL, 0);
    if (need <= 0) return NULL;
    wchar_t *w = ((size_t)need <= stk_cap) ? stk : (wchar_t *)malloc((size_t)need * sizeof(wchar_t));
    if (w == NULL) return NULL;
    if (MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, -1, w, need) <= 0) {
        if (w != stk) free(w);
        return NULL;
    }
    return w;
}
static int s1_os_open_ro(const char *path) {
    wchar_t wstk[512];
    wchar_t *wp = s1_win32_utf8_to_wide(path, wstk, 512u);
    if (wp == NULL) { errno = EINVAL; return -1; }
    int fd = _wopen(wp, _O_RDONLY | _O_BINARY);
    if (wp != wstk) free(wp);
    return fd;
}
static int s1_os_open_wo_trunc(const char *path) {
    wchar_t wstk[512];
    wchar_t *wp = s1_win32_utf8_to_wide(path, wstk, 512u);
    if (wp == NULL) { errno = EINVAL; return -1; }
    int fd = _wopen(wp, _O_WRONLY | _O_CREAT | _O_TRUNC | _O_BINARY, _S_IREAD | _S_IWRITE);
    if (wp != wstk) free(wp);
    return fd;
}
static int64_t s1_os_read_fd(int fd, void *buf, size_t len) {
    unsigned int chunk = len > 0x40000000u ? 0x40000000u : (unsigned int)len;
    return (int64_t)_read(fd, buf, chunk);
}
static int64_t s1_os_write_fd(int fd, const void *buf, size_t len) {
    unsigned int chunk = len > 0x40000000u ? 0x40000000u : (unsigned int)len;
    return (int64_t)_write(fd, buf, chunk);
}
static int s1_os_close_fd(int fd) {
    return _close(fd);
}
static int s1_os_stat_path(const char *path) {
    wchar_t wstk[512];
    wchar_t *wp = s1_win32_utf8_to_wide(path, wstk, 512u);
    if (wp == NULL) { errno = EINVAL; return -1; }
    struct _stat64 st;
    int rc = _wstat64(wp, &st);
    if (wp != wstk) free(wp);
    return rc;
}
#else
static int s1_os_open_ro(const char *path) {
#ifdef O_CLOEXEC
    return open(path, O_RDONLY | O_CLOEXEC);
#else
    return open(path, O_RDONLY);
#endif
}
static int s1_os_open_wo_trunc(const char *path) {
#ifdef O_CLOEXEC
    return open(path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0644);
#else
    return open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
#endif
}
static int64_t s1_os_read_fd(int fd, void *buf, size_t len) {
    return (int64_t)read(fd, buf, len);
}
static int64_t s1_os_write_fd(int fd, const void *buf, size_t len) {
    return (int64_t)write(fd, buf, len);
}
static int s1_os_close_fd(int fd) {
    return close(fd);
}
static int s1_os_stat_path(const char *path) {
    struct stat st;
    return stat(path, &st);
}
#endif

static int64_t s1_os_write_all_fd(int fd, const void *buf, size_t len) {
    const uint8_t *p = (const uint8_t *)buf;
    size_t off = 0u;
    while (off < len) {
        int64_t n = s1_os_write_fd(fd, p + off, len - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (n == 0) {
            errno = EIO;
            return -1;
        }
        off += (size_t)n;
    }
    return 0;
}

typedef struct S1Word { int64_t tag; int64_t val; } S1Word;

/* --- 1. Exact Deterministic Perceus Reference Counting (Zero GC) --- */
#define S1_RC_IMMORTAL    UINT64_MAX

#define S1_KIND_STR       0u  /* Atomic UTF-8 / Bytes / BigInt (aux=1) / IntervalSet (aux=2) / Rat (aux=3) */
#define S1_STR_META_ASCII (1ULL << 15) /* S1_KIND_STR flag bit 15: guaranteed pure ASCII (all bytes < 0x80) */
#define S1_AUX_BIGINT     1u  /* S1_KIND_STR aux tag for Perceus-RC arbitrary-precision int */
#define S1_AUX_ISET       2u  /* S1_KIND_STR aux tag for normalized sorted closed int64 interval set */
#define S1_AUX_RAT        3u  /* S1_KIND_STR aux tag for exact normalized rational (num / den) */
#define S1_MAP_FLAG_CONST_CACHED 16u /* S1MapNode aux bit: pinned immutable in g_const_cache */
#define S1_MAP_FLAG_SET          32u /* S1MapNode aux bit: Set collection (reduce keys, not values) */
#define S1_KIND_ARR       1u  /* S1Arr header; aux bit 0 = elem_rc, bit 7 = packed_f32, bit 8 = unboxed, bit 9 = wide_trie, bit 10 = shared_cow, bit 11 = flat */
#define S1_ARR_AUX_PACKED_F32  0x080u  /* aux bit 7 (meta bit 10 = 1024): packed 4-byte float32 buffer */
#define S1_ARR_META_PACKED_F32 ((uint64_t)S1_ARR_AUX_PACKED_F32 << 3)
#define S1_ARR_AUX_UNBOXED     0x100u  /* aux bit 8 (meta bit 11 = 2048): flat inline @unboxed structs */
#define S1_ARR_META_UNBOXED    ((uint64_t)S1_ARR_AUX_UNBOXED << 3)
#define S1_ARR_AUX_WIDE_TRIE  0x200u  /* aux bit 9 (meta bit 12 = 4096): tail-free scalar wide-leaf trie */
#define S1_ARR_META_WIDE_TRIE ((uint64_t)S1_ARR_AUX_WIDE_TRIE << 3)
#define S1_ARR_AUX_SHARED_COW 0x400u  /* aux bit 10 (meta bit 13 = 8192): shared CoW observed on len > 512 */
#define S1_ARR_META_SHARED_COW ((uint64_t)S1_ARR_AUX_SHARED_COW << 3)
#define S1_ARR_AUX_FLAT       0x800u  /* aux bit 11 (meta bit 14 = 16384): contiguous flat buffer */
#define S1_ARR_META_FLAT      ((uint64_t)S1_ARR_AUX_FLAT << 3)
#define S1_ARR_FLATTEN_MAX_LEN  524288LL
#define S1_ARR_FLATTEN_READ_W   1ULL
#define S1_ARR_FLATTEN_WRITE_W  2ULL
#define S1_ARR_COW_STRIKE_SHIFT 32u     /* 4-bit strike counter in meta[35:32] when SHARED_COW is set */
#define S1_ARR_COW_PROB_MASK    0xFFFFULL /* 16-bit probation countdown in meta[31:16] */
#define S1_ARR_COW_HYST_MAX_LEN 8192LL  /* flat scalar arrays in (512..8192] use delayed wtrie hysteresis */
#define S1_ARR_COW_HYST_STRIKES 3u      /* promote to wtrie on 4th consecutive COW; 1..3 transient COWs stay flat */
#ifndef S1_WLEAF_BITS
#define S1_WLEAF_BITS           7u      /* 128 scalar int64s per wide leaf (1024 bytes = 16 cache lines) */
#endif
#define S1_WLEAF_N            (1u << S1_WLEAF_BITS)
#define S1_WLEAF_MASK         (S1_WLEAF_N - 1u)
#ifndef S1_WINNER_BITS
#define S1_WINNER_BITS        3u      /* 8-way inner node (64 bytes = cls 8 = 1 cache line) */
#endif
#define S1_WINNER_N           (1u << S1_WINNER_BITS)
#define S1_WINNER_MASK        (S1_WINNER_N - 1u)
#define S1_WLEAF_SLAB_CAP     512u
#define S1_WINN_META          (((uint64_t)S1_ARR_AUX_WIDE_TRIE << 3) | (uint64_t)S1_KIND_ARR_INNER)
#define S1_KIND_ARR_LEAF  2u  /* S1ArrNode leaf (slots[0..used]); aux bit 0 = elem_rc */
#define S1_KIND_ARR_INNER 3u  /* S1ArrNode inner (8 child S1ArrNode* slots); aux bit 0 = elem_rc */
#define S1_KIND_MAP_NODE  4u  /* S1MapNode; aux bit 0 = key_rc, bit 1 = val_rc */
#define S1_KIND_BOX       5u  /* Struct/Tuple/Record/Env (nwords <= 48): aux = nwords, hi48 = ptr_mask */
#define S1_KIND_PAIR      6u  /* 2-word pair [w0, w1]; aux = rc mode (0..6), hi48 = tag if mode 6 */
#define S1_KIND_BOX_BIG   7u  /* Box with nwords > 48: aux = nwords, trailing uint64_t bitmap after payload */

#define S1_PAIR_NONE      0u
#define S1_PAIR_W0_RC     1u
#define S1_PAIR_W1_RC     2u
#define S1_PAIR_BOTH_RC   3u
#define S1_PAIR_TAG_ZERO  4u  /* w1 is RC iff w0 == 0 */
#define S1_PAIR_TAG_NZ    5u  /* w1 is RC iff w0 != 0 */
#define S1_PAIR_TAG_EQ    6u  /* w1 is RC iff w0 == (int64_t)hi48 */
#define S1_PAIR_TAG_IN    7u  /* w1 is RC iff w0 is in rodata tag list at hi48 */
#define S1_PAIR_TAG_NOTIN 8u  /* w1 is RC iff w0 is NOT in rodata tag list at hi48 */
#define S1_PAIR_HI_RANGE  1ULL /* hi48 marker on S1_PAIR_NONE allocated by s1_interval_from_range */

/* 16-byte Perceus RC header directly preceding every heap and static `.rodata` payload. */
typedef struct S1RcHdr {
    uint64_t rc;
    uint64_t meta;
} S1RcHdr;

static inline uint64_t s1_meta_pack(uint32_t kind, uint32_t aux12, uint64_t hi48) {
    return ((uint64_t)(kind & 7u)) | (((uint64_t)(aux12 & 0xFFFu)) << 3) | (hi48 << 16);
}
static inline uint32_t s1_hdr_kind(const S1RcHdr *h) { return (uint32_t)(h->meta & 7u); }
static inline uint32_t s1_hdr_aux(const S1RcHdr *h) { return (uint32_t)((h->meta >> 3) & 0xFFFu); }
static inline uint64_t s1_hdr_hi48(const S1RcHdr *h) { return h->meta >> 16; }
static inline S1RcHdr *s1_hdr(void *p) { return ((S1RcHdr *)p) - 1; }
static inline const S1RcHdr *s1_chdr(const void *p) { return ((const S1RcHdr *)p) - 1; }
static inline int s1_is_iset(const S1RcHdr *h) {
    return s1_hdr_kind(h) == S1_KIND_STR && s1_hdr_aux(h) == S1_AUX_ISET;
}
static inline int s1_is_rat(const S1RcHdr *h) {
    return s1_hdr_kind(h) == S1_KIND_STR && s1_hdr_aux(h) == S1_AUX_RAT;
}
typedef struct S1Rat { int64_t num; int64_t den; } S1Rat;
typedef struct S1ISet { int64_t len; int64_t pairs[]; } S1ISet;
typedef struct S1InvCacheEnt { int64_t src; int64_t vkind; int64_t vk_rc; int64_t inv; } S1InvCacheEnt;
static S1InvCacheEnt *g_inv_cache = NULL;
static size_t g_inv_cache_len = 0u;
static size_t g_inv_cache_cap = 0u;
static inline int s1_is_unique(const void *p) {
    return p != NULL && s1_chdr(p)->rc == 1u;
}

static inline int s1_tag_in_list(int64_t tag, uint64_t list_ptr) {
    if (list_ptr == 0u) return 0;
    const int64_t *tbl = (const int64_t *)(uintptr_t)list_ptr;
    int64_t n = tbl[0];
    for (int64_t i = 0; i < n; ++i) {
        if (tbl[i + 1] == tag) return 1;
    }
    return 0;
}

static int64_t g_s1_live_objects = 0;
static int64_t g_s1_alloc_bytes = 0;
int64_t g_s1_bigint_active = 0;
static uint8_t g_s1_slow_flags = 1u; /* bit 0: strict/uninit, bit 1: bigint active, bit 2: nf streams */
static uint8_t g_s1_rt_strict_nz = 1u; /* 0u iff g_s1_rt_strict == 0, else 1u (enables 2-insn cmpb+jne guard) */
static int64_t g_s1_fast_ptr_floor = INT64_MAX; /* 0 iff g_s1_slow_flags == 0u, else INT64_MAX (merges p==0 & slow_flags) */
static int64_t g_s1_strict_ptr_floor = INT64_MAX; /* 0 iff g_s1_rt_strict_nz == 0u, else INT64_MAX */
#if defined(__x86_64__) && !defined(__POPCNT__) && (defined(__GNUC__) || defined(__clang__))
static uint8_t g_s1_cpu_popcnt = 0u;
static uint8_t g_s1_popcnt_fast = 0u;
static void s1_detect_cpu_popcnt(void) {
    uint32_t eax = 1u, ebx = 0u, ecx = 0u, edx = 0u;
    __asm__("cpuid" : "+a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx));
    g_s1_cpu_popcnt = (uint8_t)((ecx >> 23) & 1u);
}
#endif
S1_INLINE void s1_sync_fast_floors(void) {
    g_s1_fast_ptr_floor = (g_s1_slow_flags == 0u) ? 0 : INT64_MAX;
    g_s1_strict_ptr_floor = (g_s1_rt_strict_nz == 0u) ? 0 : INT64_MAX;
#if defined(__x86_64__) && !defined(__POPCNT__) && (defined(__GNUC__) || defined(__clang__))
    g_s1_popcnt_fast = ((g_s1_slow_flags & 3u) == 0u) ? g_s1_cpu_popcnt : 0u;
#endif
}
S1_INLINE int64_t *s1_copy_i64_fast_end(
    int64_t *dst,
    const int64_t *src,
    size_t nwords
) {
    if (nwords > 0u) memcpy(dst, src, nwords * sizeof(int64_t));
    return dst + nwords;
}
S1_INLINE void s1_copy_i64_fast(
    int64_t *dst,
    const int64_t *src,
    size_t nwords
) {
    (void)s1_copy_i64_fast_end(dst, src, nwords);
}
static void **g_drop_stk = NULL;
static size_t g_drop_stk_cap = 0u;
static int64_t *g_const_cache = NULL;
static size_t g_const_cache_cap = 0u;
#define S1_CONST_IMM_CAP 256u
static int64_t g_const_cache_imm[S1_CONST_IMM_CAP]; /* populated ONLY when g_s1_rt_strict == 0 && immortal */
static uint64_t g_const_fast_cap = 0u; /* invariant: for all i < g_const_fast_cap, g_const_cache_imm[i] is 0 (miss) or immortal */
static size_t g_const_first_slow_slot = S1_CONST_IMM_CAP;
static int64_t *g_const_immortal = NULL;
static size_t g_const_immortal_len = 0u;
static size_t g_const_immortal_cap = 0u;

/* Beyond-Perceus size-class slab freelists (ACTIVE IDENTICALLY in BOTH strict and non-strict modes;
 * audited under ZED_RT_STRICT=1 and drained in s1_rc_atexit).
 * Invariants:
 *  - `g_s1_node_hot[c]` and `g_s1_node_slab[c].head` store payload pointers `p` (`h + 1`), eliminating
 *    `p - 16` / `h + 16` address arithmetic on hot alloc/drop paths.
 *  - Every non-NULL payload pointer in `g_s1_node_hot[c]` ALREADY has `s1_hdr(p)->rc == 1u`, so hot-cache
 *    allocations skip writing `h->rc = 1u`. `g_s1_node_slab[c]` links nodes through `*(void **)s1_hdr(p)`
 *    and restores `h->rc = 1u` on pop.
 *  - `g_s1_farr_hot[bi]` and `g_s1_farr_slab[bi]` (indexed by raw `bsfq(cap)` in `2..13`) store pre-paired
 *    flat scalar `S1Arr*` headers whose `meta == (S1_KIND_ARR | S1_ARR_META_FLAT)` (`0x4001` exact),
 *    `u.f.cap == (1LL << bi)`, `u.f.data != NULL`, and `rc == 1u` (hot) or next-link in `hdr.rc` (slab).
 *  - Under `ZED_RT_STRICT=1`, every cached node/farr preserves its `S1StrictHdr` (`magic == S1_STRICT_MAGIC`,
 *    `payload_bytes == cls * 8u`), verifies invariants on push/pop, poisons payloads with `0xDD`, traps UAF
 *    against hot/slab pointers, and frees `((S1StrictHdr *)p) - 1` in `s1_rc_atexit`.
 *  - `S1Slab.rem` counts remaining capacity down to 0, removing runtime per-class cap branches.
 *  - True live object count == `g_s1_live_objects - sum(node_hot/slab) - sum(farr_hot/slab)`. */
#define S1_NODE_SLAB_CLASSES 34u /* payload word counts 1..33 (8..264 bytes); hot cache slots 2..33 */
#define S1_NODE_SLAB_CAP     1024u
#define S1_BUF_SLAB_RAW_MIN  2u  /* raw bsfq(cap) for cap=4 */
#define S1_BUF_SLAB_RAW_LEN  14u /* raw bsfq(cap) indices 2..13 for cap = 4..8192; 0..1 unused */
#define S1_BUF_SLAB_MAX_CAP  8192u
#define S1_BUF_SLAB_CAP      256u
#define S1_BUF_SLAB_BIG_CAP  64u
#define S1_BUF_SLAB_XL_CAP   32u
#define S1_BUF_SLAB_XXL_CAP  16u
typedef struct S1Slab {
    void *head;
    uint64_t rem;
} S1Slab;
static void *g_s1_node_hot[S1_NODE_SLAB_CLASSES];
#define S1_NSL_INIT { NULL, S1_NODE_SLAB_CAP }
static S1Slab g_s1_node_slab[S1_NODE_SLAB_CLASSES] = {
    S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT,
    S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT,
    S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT,
    S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT, S1_NSL_INIT,
    S1_NSL_INIT, S1_NSL_INIT
};
#undef S1_NSL_INIT
static void *g_s1_buf_hot[S1_BUF_SLAB_RAW_LEN];
static S1Slab g_s1_buf_slab[S1_BUF_SLAB_RAW_LEN] = {
    { NULL, 0u },                  /* 0: unused */
    { NULL, 0u },                  /* 1: unused */
    { NULL, S1_BUF_SLAB_CAP },     /* 2: cap=4 */
    { NULL, S1_BUF_SLAB_CAP },     /* 3: cap=8 */
    { NULL, S1_BUF_SLAB_CAP },     /* 4: cap=16 */
    { NULL, S1_BUF_SLAB_CAP },     /* 5: cap=32 */
    { NULL, S1_BUF_SLAB_CAP },     /* 6: cap=64 */
    { NULL, S1_BUF_SLAB_CAP },     /* 7: cap=128 */
    { NULL, S1_BUF_SLAB_BIG_CAP }, /* 8: cap=256 */
    { NULL, S1_BUF_SLAB_BIG_CAP }, /* 9: cap=512 */
    { NULL, S1_BUF_SLAB_XL_CAP },  /* 10: cap=1024 */
    { NULL, S1_BUF_SLAB_XL_CAP },  /* 11: cap=2048 */
    { NULL, S1_BUF_SLAB_XXL_CAP }, /* 12: cap=4096 */
    { NULL, S1_BUF_SLAB_XXL_CAP }  /* 13: cap=8192 */
};
static void *g_s1_farr_hot[S1_BUF_SLAB_RAW_LEN];
static S1Slab g_s1_farr_slab[S1_BUF_SLAB_RAW_LEN] = {
    { NULL, 0u },                  /* 0: unused */
    { NULL, 0u },                  /* 1: unused */
    { NULL, S1_BUF_SLAB_CAP },     /* 2: cap=4 */
    { NULL, S1_BUF_SLAB_CAP },     /* 3: cap=8 */
    { NULL, S1_BUF_SLAB_CAP },     /* 4: cap=16 */
    { NULL, S1_BUF_SLAB_CAP },     /* 5: cap=32 */
    { NULL, S1_BUF_SLAB_CAP },     /* 6: cap=64 */
    { NULL, S1_BUF_SLAB_CAP },     /* 7: cap=128 */
    { NULL, S1_BUF_SLAB_BIG_CAP }, /* 8: cap=256 */
    { NULL, S1_BUF_SLAB_BIG_CAP }, /* 9: cap=512 */
    { NULL, S1_BUF_SLAB_XL_CAP },  /* 10: cap=1024 */
    { NULL, S1_BUF_SLAB_XL_CAP },  /* 11: cap=2048 */
    { NULL, S1_BUF_SLAB_XXL_CAP }, /* 12: cap=4096 */
    { NULL, S1_BUF_SLAB_XXL_CAP }  /* 13: cap=8192 */
};
static const uint64_t g_s1_buf_slab_caps[S1_BUF_SLAB_RAW_LEN] = {
    0u, 0u,
    S1_BUF_SLAB_CAP, S1_BUF_SLAB_CAP, S1_BUF_SLAB_CAP, S1_BUF_SLAB_CAP,
    S1_BUF_SLAB_CAP, S1_BUF_SLAB_CAP, S1_BUF_SLAB_BIG_CAP, S1_BUF_SLAB_BIG_CAP,
    S1_BUF_SLAB_XL_CAP, S1_BUF_SLAB_XL_CAP, S1_BUF_SLAB_XXL_CAP, S1_BUF_SLAB_XXL_CAP
};
static void *g_s1_wleaf_hot = NULL;
static S1Slab g_s1_wleaf_slab = { NULL, S1_WLEAF_SLAB_CAP };
#if UINTPTR_MAX > 0xFFFFFFFFULL
typedef char s1_slab_abi_check[(sizeof(S1Slab) == 16u && sizeof(void *) == 8u) ? 1 : -1];
S1_INLINE void **s1_node_hot_slot_from_bd2(uint64_t bd) {
    return (void **)((char *)(g_s1_node_hot + 2) + bd);
}
S1_INLINE S1Slab *s1_node_slab_from_bd2(uint64_t bd) {
    return (S1Slab *)((char *)(g_s1_node_slab + 2) + (bd << 1));
}
#else
S1_INLINE void **s1_node_hot_slot_from_bd2(uint64_t bd) {
    return &g_s1_node_hot[(bd >> 3) + 2u];
}
S1_INLINE S1Slab *s1_node_slab_from_bd2(uint64_t bd) {
    return &g_s1_node_slab[(bd >> 3) + 2u];
}
#endif

/* C9: Shared hot-slot + slab freelist pop/push helpers (always-inline, zero overhead). */
S1_INLINE void *s1_slab_pop(S1Slab *sl) {
    void *p = sl->head;
    if (__builtin_expect(p != NULL, 1)) {
        S1RcHdr *h = s1_hdr(p);
        sl->head = *(void **)h;
        sl->rem += 1u;
        h->rc = 1u;
        return p;
    }
    return NULL;
}

S1_INLINE int s1_slab_push(S1Slab *sl, void *p) {
    uint64_t rem = sl->rem;
    if (__builtin_expect(rem != 0u, 1)) {
        *(void **)s1_hdr(p) = sl->head;
        sl->head = p;
        sl->rem = rem - 1u;
        return 1;
    }
    return 0;
}

S1_INLINE void *s1_cache_pop(void **hot, S1Slab *sl) {
    void *p = *hot;
    if (__builtin_expect(p != NULL, 1)) {
        *hot = NULL;
        return p;
    }
    return s1_slab_pop(sl);
}

S1_INLINE int s1_cache_push(void **hot, S1Slab *sl, void *p) {
    if (__builtin_expect(*hot == NULL, 1)) {
        *hot = p;
        return 1;
    }
    return s1_slab_push(sl, p);
}

S1_INLINE int s1_cache_push_rc1(void **hot, S1Slab *sl, void *p) {
    if (__builtin_expect(*hot == NULL, 1)) {
        s1_hdr(p)->rc = 1u;
        *hot = p;
        return 1;
    }
    return s1_slab_push(sl, p);
}

S1_INLINE int s1_node_cache_push_norm(uint32_t cls, void *p, int set_rc1) {
    if (__builtin_expect(cls >= 2u && g_s1_node_hot[cls] == NULL, 1)) {
        S1RcHdr *h = s1_hdr(p);
        if (set_rc1) h->rc = 1u;
        h->meta = ((uint64_t)cls << 3) + S1_KIND_BOX;
        g_s1_node_hot[cls] = p;
        return 1;
    }
    return s1_slab_push(&g_s1_node_slab[cls], p);
}

S1_INLINE void *s1_buf_cache_pop(void **hot, S1Slab *sl) {
    void *p = *hot;
    if (__builtin_expect(p != NULL, 1)) {
        *hot = NULL;
        return p;
    }
    p = sl->head;
    if (__builtin_expect(p != NULL, 1)) {
        sl->head = *(void **)p;
        sl->rem += 1u;
        return p;
    }
    return NULL;
}

S1_INLINE int s1_buf_cache_push(void **hot, S1Slab *sl, void *p) {
    if (__builtin_expect(*hot == NULL, 1)) {
        *hot = p;
        return 1;
    }
    uint64_t rem = sl->rem;
    if (__builtin_expect(rem != 0u, 1)) {
        *(void **)p = sl->head;
        sl->head = p;
        sl->rem = rem - 1u;
        return 1;
    }
    return 0;
}
static int g_atexit_reg = 0;
static char *g_s1_self_exe_heap = NULL;
static int64_t g_s1_stdin_lines_cache = 0;
static int g_s1_stdin_lines_cached = 0;
static size_t g_s1_last_utf8_err_off = 0u;
static uintptr_t *g_s1_alloc_set = NULL;
static size_t g_s1_alloc_set_cap = 0u;
static size_t g_s1_alloc_set_live = 0u;
static size_t g_s1_alloc_set_used = 0u;
static uintptr_t g_s1_heap_min = UINTPTR_MAX;
static uintptr_t g_s1_heap_max = 0u;

static inline size_t s1_ptr_hash(uintptr_t u) {
    uint64_t x = (uint64_t)(u >> 3);
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return (size_t)x;
}

static S1_NOINLINE void s1_oom_abort(const char *ctx);

static void s1_alloc_set_rehash(size_t ncap) {
    if (ncap < 64u) ncap = 64u;
    if (ncap > SIZE_MAX / sizeof(uintptr_t)) s1_oom_abort("s1_alloc_set_rehash");
    uintptr_t *nt = (uintptr_t *)calloc(ncap, sizeof(uintptr_t));
    if (nt == NULL) s1_oom_abort("s1_alloc_set_rehash");
    size_t mask = ncap - 1u;
    size_t live = 0u;
    for (size_t i = 0u; i < g_s1_alloc_set_cap; ++i) {
        uintptr_t v = g_s1_alloc_set[i];
        if (v > 1u) {
            size_t idx = s1_ptr_hash(v) & mask;
            while (nt[idx] != 0u) idx = (idx + 1u) & mask;
            nt[idx] = v;
            live += 1u;
        }
    }
    free(g_s1_alloc_set);
    g_s1_alloc_set = nt;
    g_s1_alloc_set_cap = ncap;
    g_s1_alloc_set_live = live;
    g_s1_alloc_set_used = live;
}

static void s1_alloc_set_insert(const void *p) {
    uintptr_t u = (uintptr_t)p;
    if (u <= 1u) return;
    if (u < g_s1_heap_min) g_s1_heap_min = u;
    if (u > g_s1_heap_max) g_s1_heap_max = u;
    if (g_s1_alloc_set_cap == 0u) {
        s1_alloc_set_rehash(256u);
    } else if ((g_s1_alloc_set_used + 1u) * 2u >= g_s1_alloc_set_cap) {
        size_t ncap = (g_s1_alloc_set_live * 4u < g_s1_alloc_set_cap)
            ? g_s1_alloc_set_cap
            : (g_s1_alloc_set_cap * 2u);
        s1_alloc_set_rehash(ncap);
    }
    size_t mask = g_s1_alloc_set_cap - 1u;
    size_t idx = s1_ptr_hash(u) & mask;
    size_t first_tomb = (size_t)-1;
    while (g_s1_alloc_set[idx] != 0u) {
        if (g_s1_alloc_set[idx] == u) return;
        if (g_s1_alloc_set[idx] == 1u && first_tomb == (size_t)-1) first_tomb = idx;
        idx = (idx + 1u) & mask;
    }
    if (first_tomb != (size_t)-1) {
        g_s1_alloc_set[first_tomb] = u;
    } else {
        g_s1_alloc_set[idx] = u;
        g_s1_alloc_set_used += 1u;
    }
    g_s1_alloc_set_live += 1u;
}

static void s1_alloc_set_remove(const void *p) {
    if (g_s1_alloc_set_cap == 0u) return;
    uintptr_t u = (uintptr_t)p;
    size_t mask = g_s1_alloc_set_cap - 1u;
    size_t idx = s1_ptr_hash(u) & mask;
    while (g_s1_alloc_set[idx] != 0u) {
        if (g_s1_alloc_set[idx] == u) {
            g_s1_alloc_set[idx] = 1u;
            g_s1_alloc_set_live -= 1u;
            return;
        }
        idx = (idx + 1u) & mask;
    }
}

static int s1_alloc_set_has(uintptr_t u) {
    if (g_s1_alloc_set_cap == 0u || u <= 1u) return 0;
    size_t mask = g_s1_alloc_set_cap - 1u;
    size_t idx = s1_ptr_hash(u) & mask;
    while (g_s1_alloc_set[idx] != 0u) {
        if (g_s1_alloc_set[idx] == u) return 1;
        idx = (idx + 1u) & mask;
    }
    return 0;
}

/* C118: 64 KiB aligned chunk allocator with inline 512B live bitmap (1 bit per 16B granule).
 * Eliminates per-object hash-table tracking and malloc headers for small non-strict allocations
 * (<= 4096B), reducing 2M-string loops to O(1) bump/freelist + 1-bit live test. */
#define S1_CHUNK_SHIFT   16u
#define S1_CHUNK_SIZE    (1u << S1_CHUNK_SHIFT)
#define S1_CHUNK_MASK    (~((uintptr_t)S1_CHUNK_SIZE - 1u))
#define S1_CHUNK_NUM_CLS 19u

typedef struct S1Chunk {
    uint64_t live_bits[64]; /* 4096 bits = 1 bit per 16B granule in 64 KiB chunk */
    struct S1Chunk *next_avail;
    struct S1Chunk *prev_avail;
    struct S1Chunk *all_next;
    struct S1Chunk *all_prev;
    void *freelist;
    uint32_t stride;
    uint32_t bump;
    uint32_t live_count;
    uint32_t cls_idx;
    uint32_t on_avail;
    uint32_t pad_;
} S1Chunk;
typedef char s1_chunk_hdr_align_check[(sizeof(S1Chunk) % 16u == 0u && sizeof(S1Chunk) < 1024u) ? 1 : -1];

static const uint32_t g_s1_chunk_strides[S1_CHUNK_NUM_CLS] = {
    32u, 48u, 64u, 80u, 96u, 112u, 128u, 160u, 192u, 256u,
    288u, 384u, 512u, 768u, 1024u, 1536u, 2048u, 3072u, 4096u
};
static S1Chunk *g_s1_cls_avail[S1_CHUNK_NUM_CLS];
static S1Chunk *g_s1_all_chunks = NULL;
static uintptr_t *g_s1_chunk_set = NULL;
static size_t g_s1_chunk_set_cap = 0u;
static size_t g_s1_chunk_set_live = 0u;
static size_t g_s1_chunk_set_used = 0u;

static inline size_t s1_chunk_hash(uintptr_t base) {
    uint64_t x = (uint64_t)(base >> S1_CHUNK_SHIFT);
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return (size_t)x;
}

static void s1_chunk_set_rehash(size_t ncap) {
    if (ncap < 64u) ncap = 64u;
    if (ncap > SIZE_MAX / sizeof(uintptr_t)) s1_oom_abort("s1_chunk_set_rehash");
    uintptr_t *nt = (uintptr_t *)calloc(ncap, sizeof(uintptr_t));
    if (nt == NULL) s1_oom_abort("s1_chunk_set_rehash");
    size_t mask = ncap - 1u;
    size_t live = 0u;
    for (size_t i = 0u; i < g_s1_chunk_set_cap; ++i) {
        uintptr_t v = g_s1_chunk_set[i];
        if (v > 1u) {
            size_t idx = s1_chunk_hash(v) & mask;
            while (nt[idx] != 0u) idx = (idx + 1u) & mask;
            nt[idx] = v;
            live += 1u;
        }
    }
    free(g_s1_chunk_set);
    g_s1_chunk_set = nt;
    g_s1_chunk_set_cap = ncap;
    g_s1_chunk_set_live = live;
    g_s1_chunk_set_used = live;
}

static void s1_chunk_set_insert(uintptr_t base) {
    if (g_s1_chunk_set_cap == 0u) {
        s1_chunk_set_rehash(64u);
    } else if ((g_s1_chunk_set_used + 1u) * 2u >= g_s1_chunk_set_cap) {
        size_t ncap = (g_s1_chunk_set_live * 4u < g_s1_chunk_set_cap)
            ? g_s1_chunk_set_cap
            : (g_s1_chunk_set_cap * 2u);
        s1_chunk_set_rehash(ncap);
    }
    size_t mask = g_s1_chunk_set_cap - 1u;
    size_t idx = s1_chunk_hash(base) & mask;
    size_t first_tomb = (size_t)-1;
    while (g_s1_chunk_set[idx] != 0u) {
        if (g_s1_chunk_set[idx] == base) return;
        if (g_s1_chunk_set[idx] == 1u && first_tomb == (size_t)-1) first_tomb = idx;
        idx = (idx + 1u) & mask;
    }
    if (first_tomb != (size_t)-1) {
        g_s1_chunk_set[first_tomb] = base;
    } else {
        g_s1_chunk_set[idx] = base;
        g_s1_chunk_set_used += 1u;
    }
    g_s1_chunk_set_live += 1u;
}

static void s1_chunk_set_remove(uintptr_t base) {
    if (g_s1_chunk_set_cap == 0u) return;
    size_t mask = g_s1_chunk_set_cap - 1u;
    size_t idx = s1_chunk_hash(base) & mask;
    while (g_s1_chunk_set[idx] != 0u) {
        if (g_s1_chunk_set[idx] == base) {
            g_s1_chunk_set[idx] = 1u;
            g_s1_chunk_set_live -= 1u;
            return;
        }
        idx = (idx + 1u) & mask;
    }
}

static inline int s1_chunk_set_has(uintptr_t base) {
    if (g_s1_chunk_set_cap == 0u || base <= 1u) return 0;
    size_t mask = g_s1_chunk_set_cap - 1u;
    size_t idx = s1_chunk_hash(base) & mask;
    while (g_s1_chunk_set[idx] != 0u) {
        if (g_s1_chunk_set[idx] == base) return 1;
        idx = (idx + 1u) & mask;
    }
    return 0;
}

static S1Chunk *s1_aligned_alloc_64k(void) {
    void *mem = NULL;
#if defined(_WIN32)
    mem = _aligned_malloc(S1_CHUNK_SIZE, S1_CHUNK_SIZE);
    if (mem == NULL) s1_oom_abort("s1_aligned_alloc_64k");
#else
    if (posix_memalign(&mem, S1_CHUNK_SIZE, S1_CHUNK_SIZE) != 0 || mem == NULL) {
        s1_oom_abort("s1_aligned_alloc_64k");
    }
#endif
    return (S1Chunk *)mem;
}

static void s1_aligned_free_64k(S1Chunk *ch) {
#if defined(_WIN32)
    _aligned_free(ch);
#else
    free(ch);
#endif
}

static inline int s1_chunk_cls_for(size_t total) {
    if (total <= 128u) {
        if (total <= 32u) return 0;
        return (int)(((total + 15u) >> 4) - 2u);
    }
    if (total <= 256u) return total <= 160u ? 7 : (total <= 192u ? 8 : 9);
    if (total <= 512u) return total <= 288u ? 10 : (total <= 384u ? 11 : 12);
    if (total <= 1536u) return total <= 768u ? 13 : (total <= 1024u ? 14 : 15);
    if (total <= 4096u) return total <= 2048u ? 16 : (total <= 3072u ? 17 : 18);
    return -1;
}

static void s1_chunk_avail_push(S1Chunk *ch) {
    uint32_t c = ch->cls_idx;
    ch->prev_avail = NULL;
    ch->next_avail = g_s1_cls_avail[c];
    if (g_s1_cls_avail[c] != NULL) g_s1_cls_avail[c]->prev_avail = ch;
    g_s1_cls_avail[c] = ch;
    ch->on_avail = 1u;
}

static void s1_chunk_avail_unlink(S1Chunk *ch) {
    if (!ch->on_avail) return;
    uint32_t c = ch->cls_idx;
    if (ch->prev_avail != NULL) ch->prev_avail->next_avail = ch->next_avail;
    else g_s1_cls_avail[c] = ch->next_avail;
    if (ch->next_avail != NULL) ch->next_avail->prev_avail = ch->prev_avail;
    ch->prev_avail = NULL;
    ch->next_avail = NULL;
    ch->on_avail = 0u;
}

static S1Chunk *s1_chunk_new(uint32_t cls) {
    S1Chunk *ch = s1_aligned_alloc_64k();
    memset(ch, 0, sizeof(S1Chunk));
    ch->stride = g_s1_chunk_strides[cls];
    ch->bump = (uint32_t)sizeof(S1Chunk);
    ch->cls_idx = cls;
    ch->all_next = g_s1_all_chunks;
    if (g_s1_all_chunks != NULL) g_s1_all_chunks->all_prev = ch;
    g_s1_all_chunks = ch;
    uintptr_t base = (uintptr_t)ch;
    if (base < g_s1_heap_min) g_s1_heap_min = base;
    if (base + (uintptr_t)(S1_CHUNK_SIZE - 1u) > g_s1_heap_max) {
        g_s1_heap_max = base + (uintptr_t)(S1_CHUNK_SIZE - 1u);
    }
    s1_chunk_set_insert(base);
    s1_chunk_avail_push(ch);
    return ch;
}

static void *s1_chunk_alloc_cls(uint32_t cls, uint64_t meta) {
    S1Chunk *ch = g_s1_cls_avail[cls];
    if (__builtin_expect(ch == NULL, 0)) ch = s1_chunk_new(cls);
    void *raw;
    if (ch->freelist != NULL) {
        raw = ch->freelist;
        ch->freelist = *(void **)raw;
    } else {
        raw = (void *)((uint8_t *)ch + ch->bump);
        ch->bump += ch->stride;
    }
    if (ch->freelist == NULL && ch->bump + ch->stride > S1_CHUNK_SIZE) {
        s1_chunk_avail_unlink(ch);
    }
    ch->live_count += 1u;
    S1RcHdr *h = (S1RcHdr *)raw;
    h->rc = 1u;
    h->meta = meta;
    void *res = (void *)(h + 1);
    uint32_t g = (uint32_t)(((uintptr_t)res & (uintptr_t)(S1_CHUNK_SIZE - 1u)) >> 4);
    ch->live_bits[g >> 6] |= (1ULL << (g & 63u));
    g_s1_live_objects += 1;
    g_s1_alloc_bytes += (int64_t)ch->stride;
    return res;
}

static int s1_chunk_try_free(void *p) {
    uintptr_t u = (uintptr_t)p;
    if ((u & 15u) != 0u || g_s1_chunk_set_live == 0u) return 0;
    uintptr_t base = u & S1_CHUNK_MASK;
    if (!s1_chunk_set_has(base)) return 0;
    S1Chunk *ch = (S1Chunk *)base;
    uint32_t g = (uint32_t)((u & (uintptr_t)(S1_CHUNK_SIZE - 1u)) >> 4);
    ch->live_bits[g >> 6] &= ~(1ULL << (g & 63u));
    ch->live_count -= 1u;
    void *raw = (void *)s1_hdr(p);
    *(void **)raw = ch->freelist;
    ch->freelist = raw;
    if (ch->live_count == 0u) {
        int has_other = ch->on_avail
            ? (ch->next_avail != NULL || ch->prev_avail != NULL)
            : (g_s1_cls_avail[ch->cls_idx] != NULL);
        if (has_other) {
            s1_chunk_avail_unlink(ch);
            if (ch->all_prev != NULL) ch->all_prev->all_next = ch->all_next;
            else g_s1_all_chunks = ch->all_next;
            if (ch->all_next != NULL) ch->all_next->all_prev = ch->all_prev;
            s1_chunk_set_remove(base);
            s1_aligned_free_64k(ch);
            return 1;
        }
        ch->bump = (uint32_t)sizeof(S1Chunk);
        ch->freelist = NULL;
        if (!ch->on_avail) s1_chunk_avail_push(ch);
    } else if (!ch->on_avail) {
        s1_chunk_avail_push(ch);
    }
    return 1;
}

static void s1_free_backing_nostrict(void *p) {
    if (!s1_chunk_try_free(p)) {
        s1_alloc_set_remove(p);
        free(s1_hdr(p));
    }
}

static void s1_chunk_atexit_free(void) {
    S1Chunk *ch = g_s1_all_chunks;
    while (ch != NULL) {
        S1Chunk *nxt = ch->all_next;
        s1_aligned_free_64k(ch);
        ch = nxt;
    }
    g_s1_all_chunks = NULL;
    memset(g_s1_cls_avail, 0, sizeof(g_s1_cls_avail));
    free(g_s1_chunk_set);
    g_s1_chunk_set = NULL;
    g_s1_chunk_set_cap = 0u;
    g_s1_chunk_set_live = 0u;
    g_s1_chunk_set_used = 0u;
}

static void s1_rodata_atexit_free(void);

#if defined(__GNUC__) || defined(__clang__)
__attribute__((unused))
#endif
static int s1_is_live_heap_obj(int64_t w) {
    if (w == 0 || (w & 7) != 0) return 0;
    if ((((uint64_t)w & 0xFFFFFFFFFF000000ULL) == 0x5A45444249000000ULL)) return 0;
    uintptr_t u = (uintptr_t)w;
    if (u < g_s1_heap_min || u > g_s1_heap_max) return 0;
    int found = 0;
    if ((u & 15u) == 0u && g_s1_chunk_set_live != 0u) {
        uintptr_t base = u & S1_CHUNK_MASK;
        if (s1_chunk_set_has(base)) {
            const S1Chunk *ch = (const S1Chunk *)base;
            uint32_t g = (uint32_t)((u & (uintptr_t)(S1_CHUNK_SIZE - 1u)) >> 4);
            if ((ch->live_bits[g >> 6] & (1ULL << (g & 63u))) != 0ULL) found = 1;
        }
    }
    if (!found && !s1_alloc_set_has(u)) return 0;
    const void *p = (const void *)u;
    const S1RcHdr *h = s1_chdr(p);
    if (h->rc == 0u) return 0;
    if (h->rc != S1_RC_IMMORTAL && (uintptr_t)h->rc >= g_s1_heap_min && (uintptr_t)h->rc <= g_s1_heap_max) {
        return 0;
    }
    if (h->rc == 1u) {
        if (g_s1_wleaf_hot == p) return 0;
        for (uint32_t c = 1u; c < S1_NODE_SLAB_CLASSES; ++c) {
            if (g_s1_node_hot[c] == p) return 0;
        }
        for (uint32_t b = S1_BUF_SLAB_RAW_MIN; b < S1_BUF_SLAB_RAW_LEN; ++b) {
            if (g_s1_farr_hot[b] == p) return 0;
        }
    }
    return 1;
}

static int s1_is_live_rt_obj(int64_t w);
static S1_NOINLINE int64_t s1_idx_clamp_i64_slow(int64_t v);
static inline int64_t s1_idx_clamp_i64(int64_t v) {
    if (__builtin_expect((((uint64_t)v & 0xFFFFFFFFFF000000ULL) == 0x5A45444249000000ULL), 0)) {
        return s1_idx_clamp_i64_slow(v);
    }
    return v;
}

static void s1_rc_atexit(void);
#ifdef __linux__
static void s1_pmu_atexit_close(void);
#endif
static void s1_memo1_atexit_free(void);
static const struct S1Str *g_s1_ro_ascii_ptr = NULL;
static int g_s1_ro_ascii_val = 0;
void s1_rc_dup(int64_t p_i64);
void s1_rc_drop(int64_t p_i64);

typedef struct S1BigInt {
    int32_t sign;
    uint32_t slot;
    uint32_t len;
    uint32_t magic; /* S1_BI_MAGIC when live, 0 when unregistered; keeps sizeof(S1BigInt)==16 & limbs[] 8B-aligned */
    uint32_t limbs[];
} S1BigInt;

#define S1_BI_TAG_MASK  0xFFFFFFFFFF000000ULL
#define S1_BI_TAG_VAL   0x5A45444249000000ULL
#define S1_BI_SLOT_MAX  0x00FFFFFFu  /* 24-bit slot index in [1..16777215] */
#define S1_BI_MAGIC     0x5A424901u  /* "ZBI\1" live magic */

S1_INLINE int64_t s1_bi_pack_handle(uint32_t sl) {
    return (int64_t)(S1_BI_TAG_VAL | ((uint64_t)sl & S1_BI_SLOT_MAX));
}

typedef struct S1BigIntInline {
    S1RcHdr hdr;
    int32_t sign;
    uint32_t slot;
    uint32_t len;
    uint32_t magic;
    uint32_t limbs[4];
} S1BigIntInline;
typedef char s1_bi_inline_abi_check[(sizeof(S1BigIntInline) == 48u && sizeof(S1BigInt) == 16u) ? 1 : -1];

static S1BigIntInline g_bi_inline1 = {
    { 0u, ((uint64_t)S1_AUX_BIGINT << 3) | (uint64_t)S1_KIND_STR },
    1, 1u, 0u, 0u, { 0u, 0u, 0u, 0u }
};
static S1BigInt *g_bi_slot1 = NULL;
static int64_t g_bi_slot1_handle = (int64_t)S1_BI_TAG_VAL; /* impossible handle when slot 1 is empty */
static uint64_t g_bi_slot1_lo = 0ULL; /* exact two's-complement low 64 bits of g_bi_slot1 when non-NULL */
static uint8_t g_bi_slot1_used = 0u;
static S1BigInt **g_bi_slots = NULL;
static size_t g_bi_slots_cap = 0u;
static uint32_t g_bi_next_slot = 2u;
static uint32_t *g_bi_free = NULL;
static size_t g_bi_free_len = 0u;
static size_t g_bi_free_cap = 0u;

static void s1_bi_unregister(S1BigInt *bi) {
    uint32_t sl = bi->slot;
    bi->magic = 0u;
    if (sl == 1u && g_bi_slot1 == bi) {
        g_bi_slot1 = NULL;
        g_bi_slot1_handle = (int64_t)S1_BI_TAG_VAL;
        g_s1_bigint_active -= 1;
        if (g_s1_bigint_active == 0) {
            g_s1_slow_flags &= (uint8_t)~2u;
            s1_sync_fast_floors();
        }
    } else if (sl >= 2u && (size_t)sl < g_bi_slots_cap && g_bi_slots[sl] == bi) {
        g_bi_slots[sl] = NULL;
        g_s1_bigint_active -= 1;
        if (g_s1_bigint_active == 0) {
            g_s1_slow_flags &= (uint8_t)~2u;
            s1_sync_fast_floors();
        }
        if (g_bi_free_len == g_bi_free_cap) {
            size_t ncap = g_bi_free_cap == 0u ? 16u : g_bi_free_cap * 2u;
            uint32_t *nf = (uint32_t *)realloc(g_bi_free, ncap * sizeof(uint32_t));
            if (nf != NULL) { g_bi_free = nf; g_bi_free_cap = ncap; }
        }
        if (g_bi_free_len < g_bi_free_cap) g_bi_free[g_bi_free_len++] = sl;
    }
    if ((void *)bi != (void *)&g_bi_inline1.sign) bi->slot = 0u;
}

static inline int s1_is_heap_ptr(int64_t w) {
    uintptr_t u = (uintptr_t)w;
#if UINTPTR_MAX > 0xFFFFFFFFULL
    if (u >= (uintptr_t)0x0000800000000000ULL) return 0;
#endif
    return u >= 0x10000u && (u & 7u) == 0u && (((uint64_t)w & S1_BI_TAG_MASK) != S1_BI_TAG_VAL);
}

/* --- 1b. Opt-in ZED_RT_STRICT=1 Hardened Audit Runtime --- */
#define S1_STRICT_MAGIC       0x5A45445254303031ULL
#define S1_STRICT_TOMBSTONE   0xDEAD5A4544525400ULL
#define S1_STRICT_EXIT_CODE   87
#define S1_QUARANTINE_CAP     1024u

typedef struct S1StrictHdr {
    uint64_t magic;
    uint64_t payload_bytes;
    S1RcHdr  hdr;
} S1StrictHdr;

static int g_s1_rt_strict = -1; /* -1 = uninit, 0 = off, 1 = on */
static S1StrictHdr *g_strict_quarantine[S1_QUARANTINE_CAP];
static size_t g_strict_q_idx = 0u;

static S1_NOINLINE void s1_rt_strict_init_slow(void) {
    if (!g_atexit_reg) { g_atexit_reg = 1; atexit(s1_rc_atexit); }
#if defined(__x86_64__) && !defined(__POPCNT__) && (defined(__GNUC__) || defined(__clang__))
    s1_detect_cpu_popcnt();
#endif
    const char *v = getenv("ZED_RT_STRICT");
    g_s1_rt_strict = (v != NULL && v[0] == '1') ? 1 : 0;
    if (g_s1_rt_strict == 0) {
        g_s1_rt_strict_nz = 0u;
        g_s1_slow_flags &= (uint8_t)~1u;
    } else {
        g_s1_rt_strict_nz = 1u;
        g_s1_slow_flags |= 1u;
    }
    s1_sync_fast_floors();
}

S1_INLINE int s1_rt_strict_on(void) {
    if (__builtin_expect(g_s1_rt_strict < 0, 0)) s1_rt_strict_init_slow();
    return __builtin_expect(g_s1_rt_strict == 1, 0);
}

int64_t s1_rt_strict_enabled(void) { return (int64_t)s1_rt_strict_on(); }

static void s1_strict_trap(const char *ctx, const char *reason, uintptr_t ptr_val, uint64_t detail) {
    fprintf(stderr, "zed-rt-strict: %s in %s (ptr=0x%llx, detail=0x%llx)\n",
            reason, ctx, (unsigned long long)ptr_val, (unsigned long long)detail);
    fflush(stdout);
    fflush(stderr);
    _exit(S1_STRICT_EXIT_CODE);
}

static void s1_strict_audit_ptr(int64_t p_i64, const char *ctx) {
    if (p_i64 == 0) return;
    if (!s1_is_heap_ptr(p_i64)) {
        s1_strict_trap(ctx, "invalid or non-heap pointer", (uintptr_t)p_i64, (uint64_t)p_i64);
    }
    const void *p = (const void *)(uintptr_t)p_i64;
    const S1RcHdr *h = s1_chdr(p);
    if (h->rc == S1_RC_IMMORTAL) {
        uint32_t kind = s1_hdr_kind(h);
        if (kind > S1_KIND_BOX_BIG) {
            s1_strict_trap(ctx, "corrupt immortal kind", (uintptr_t)p_i64, (uint64_t)kind);
        }
        return;
    }
    const S1StrictHdr *sh = ((const S1StrictHdr *)p) - 1;
    if (sh->magic == S1_STRICT_TOMBSTONE) {
        s1_strict_trap(ctx, "use-after-free or double-drop (tombstone magic)", (uintptr_t)p_i64, sh->magic);
    }
    if (sh->magic != S1_STRICT_MAGIC) {
        s1_strict_trap(ctx, "corrupt header magic", (uintptr_t)p_i64, sh->magic);
    }
    if (h->rc == 0u) {
        s1_strict_trap(ctx, "rc == 0 (double-drop or use-after-free)", (uintptr_t)p_i64, h->rc);
    }
    if (s1_is_heap_ptr((int64_t)h->rc)) {
        s1_strict_trap(ctx, "use-after-free or double-drop (slab-linked node)", (uintptr_t)p_i64, h->rc);
    }
    uint32_t kind = s1_hdr_kind(h);
    uint32_t aux = s1_hdr_aux(h);
    if (kind == S1_KIND_STR && aux > S1_AUX_RAT) {
        s1_strict_trap(ctx, "unknown S1_KIND_STR aux tag", (uintptr_t)p_i64, (uint64_t)aux);
    }
    if (kind == S1_KIND_PAIR && aux > S1_PAIR_TAG_NOTIN) {
        s1_strict_trap(ctx, "unknown S1_KIND_PAIR rc policy", (uintptr_t)p_i64, (uint64_t)aux);
    }
    if (kind == S1_KIND_ARR) {
        if ((aux & S1_ARR_AUX_PACKED_F32) != 0u) {
            if ((aux & (S1_ARR_AUX_FLAT | S1_ARR_AUX_WIDE_TRIE | S1_ARR_AUX_UNBOXED | 1u)) != 0u) {
                s1_strict_trap(ctx, "invalid S1_ARR_AUX_PACKED_F32 flags", (uintptr_t)p_i64, (uint64_t)aux);
            }
            if (sh->payload_bytes != 24u) {
                s1_strict_trap(ctx, "wrong payload_bytes for packed f32 S1Arr", (uintptr_t)p_i64, sh->payload_bytes);
            }
            int64_t len = ((const int64_t *)p)[0];
            int64_t cap = ((const int64_t *)p)[1];
            const void *data = *(const void *const *)(((const int64_t *)p) + 2);
            if (len < 0 || cap < len) {
                s1_strict_trap(ctx, "corrupt packed f32 len/cap", (uintptr_t)p_i64, (uint64_t)cap);
            }
            if ((cap > 0 && data == NULL) || (cap == 0 && data != NULL)) {
                s1_strict_trap(ctx, "corrupt packed f32 buffer", (uintptr_t)p_i64, (uint64_t)(uintptr_t)data);
            }
        } else if ((aux & S1_ARR_AUX_UNBOXED) != 0u) {
            if ((aux & S1_ARR_AUX_FLAT) == 0u || (aux & (S1_ARR_AUX_WIDE_TRIE | 1u)) != 0u) {
                s1_strict_trap(ctx, "invalid S1_ARR_AUX_UNBOXED flags", (uintptr_t)p_i64, (uint64_t)aux);
            }
            if (sh->payload_bytes != 24u) {
                s1_strict_trap(ctx, "wrong payload_bytes for unboxed S1Arr", (uintptr_t)p_i64, sh->payload_bytes);
            }
            uint64_t ew = s1_hdr_hi48(h);
            if (ew == 0u || ew > 65535u) {
                s1_strict_trap(ctx, "corrupt unboxed elem_words", (uintptr_t)p_i64, ew);
            }
            int64_t len = ((const int64_t *)p)[0];
            int64_t cap = ((const int64_t *)p)[1];
            const void *data = *(const void *const *)(((const int64_t *)p) + 2);
            if (len < 0 || cap < 0) {
                s1_strict_trap(ctx, "corrupt unboxed len/cap", (uintptr_t)p_i64, (uint64_t)cap);
            }
            if (cap == 0) {
                if (len != 0 || data != NULL) {
                    s1_strict_trap(ctx, "corrupt empty unboxed buffer", (uintptr_t)p_i64, (uint64_t)len);
                }
            } else {
                if (data == NULL) {
                    s1_strict_trap(ctx, "null unboxed buffer with cap > 0", (uintptr_t)p_i64, (uint64_t)cap);
                }
                if (cap < 4 || (((uint64_t)cap & ((uint64_t)cap - 1u)) != 0u)) {
                    s1_strict_trap(ctx, "non-power-of-two unboxed buffer cap", (uintptr_t)p_i64, (uint64_t)cap);
                }
                if ((uint64_t)len > (uint64_t)cap / ew) {
                    s1_strict_trap(ctx, "unboxed len*elem_words exceeds cap", (uintptr_t)p_i64, (uint64_t)len);
                }
            }
        }
    }
    if (h->rc == 1u) {
        if (kind == S1_KIND_BOX && aux >= 2u && aux < S1_NODE_SLAB_CLASSES && g_s1_node_hot[aux] == p) {
            s1_strict_trap(ctx, "use-after-free or double-drop (hot-cached node)", (uintptr_t)p_i64, (uint64_t)aux);
        }
        if (kind == S1_KIND_ARR && (aux & S1_ARR_AUX_FLAT) != 0u) {
            int64_t cap = ((const int64_t *)p)[1];
            if (((uint64_t)cap - 4u) <= (S1_BUF_SLAB_MAX_CAP - 4u)) {
                uint64_t bi = (uint64_t)__builtin_ctzll((uint64_t)cap);
                if (bi < S1_BUF_SLAB_RAW_LEN && g_s1_farr_hot[bi] == p) {
                    s1_strict_trap(ctx, "use-after-free or double-drop (hot-cached farr)", (uintptr_t)p_i64, bi);
                }
            }
        }
        if (kind == S1_KIND_ARR_LEAF && (aux & S1_ARR_AUX_WIDE_TRIE) != 0u && g_s1_wleaf_hot == p) {
            s1_strict_trap(ctx, "use-after-free or double-drop (hot-cached wleaf)", (uintptr_t)p_i64, (uint64_t)aux);
        }
    }
}

static S1_NOINLINE void s1_strict_check_kind_slow(int64_t p_i64, uint32_t expected_kind, const char *ctx) {
    s1_strict_audit_ptr(p_i64, ctx);
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)p_i64);
    uint32_t got = s1_hdr_kind(h);
    if (got != expected_kind) {
        s1_strict_trap(ctx, "header kind mismatch", (uintptr_t)p_i64, ((uint64_t)expected_kind << 8) | got);
    }
}

S1_INLINE void s1_strict_check_kind(int64_t p_i64, uint32_t expected_kind, const char *ctx) {
    if (__builtin_expect(!s1_rt_strict_on() || p_i64 == 0, 1)) return;
    s1_strict_check_kind_slow(p_i64, expected_kind, ctx);
}

static inline int s1_pair_w1_is_rc(const S1RcHdr *h, const int64_t *ws) {
    uint32_t aux = s1_hdr_aux(h);
    if (aux > S1_PAIR_TAG_NOTIN && s1_rt_strict_on()) {
        s1_strict_trap("s1_pair_w1_is_rc", "unknown pair RC policy", (uintptr_t)ws, (uint64_t)aux);
    }
    return (aux == S1_PAIR_W1_RC || aux == S1_PAIR_BOTH_RC ||
            (aux == S1_PAIR_TAG_ZERO && ws[0] == 0) ||
            (aux == S1_PAIR_TAG_NZ && ws[0] != 0) ||
            (aux == S1_PAIR_TAG_EQ && ws[0] == (int64_t)s1_hdr_hi48(h)) ||
            (aux == S1_PAIR_TAG_IN && s1_tag_in_list(ws[0], s1_hdr_hi48(h))) ||
            (aux == S1_PAIR_TAG_NOTIN && !s1_tag_in_list(ws[0], s1_hdr_hi48(h))));
}

static inline int s1_box_slot_is_rc(const S1RcHdr *h, const int64_t *ws, uint32_t fpos) {
    uint32_t kind = s1_hdr_kind(h);
    if (kind == S1_KIND_BOX) {
        return fpos < 48u && (((s1_hdr_hi48(h) >> fpos) & 1u) != 0u);
    }
    if (kind == S1_KIND_BOX_BIG) {
        size_t nw = (size_t)s1_hdr_hi48(h);
        if ((size_t)fpos >= nw) return 0;
        const uint64_t *bm = (const uint64_t *)(ws + nw);
        return ((bm[fpos >> 6] >> (fpos & 63u)) & 1u) != 0u;
    }
    return 0;
}

/* Forward declarations of container payload types needed by iterative drop. */
typedef struct S1Str { int64_t len; uint8_t bytes[]; } S1Str;
typedef struct S1ArrNode { int64_t slots[8]; int64_t used; } S1ArrNode;
typedef struct S1Arr {
    int64_t len;
    union {
        struct { int64_t cap; int64_t *data; } f;       /* when S1_ARR_AUX_FLAT is set */
        struct { uintptr_t rs; S1ArrNode *tail; } t;    /* legacy 8-way trie fallback */
        int64_t inl[2];                                  /* legacy inline <=2 */
    } u;
} S1Arr;
typedef char s1_arr_abi_size_check[(sizeof(S1Arr) == 24) ? 1 : -1];
typedef struct S1MapNode {
    int32_t size, height;
    int64_t key, val;
    struct S1MapNode *left, *right;
} S1MapNode;
typedef char s1_map_abi_size_check[(sizeof(S1MapNode) == (UINTPTR_MAX > 0xFFFFFFFFULL ? 40u : 32u)) ? 1 : -1];
typedef char s1_arrnode_abi_size_check[(sizeof(S1ArrNode) == 72u) ? 1 : -1];
typedef char s1_rat_abi_size_check[(sizeof(S1Rat) == 16u) ? 1 : -1];

S1_INLINE uint32_t s1_str_slab_cls(size_t payload_bytes) {
    if (payload_bytes > 32u * 8u) return 0u;
    uint32_t w = (uint32_t)((payload_bytes + 7u) >> 3);
    if (w <= 4u) return w < 2u ? 2u : w;
    if (w <= 8u) return 8u;
    if (w <= 16u) return 16u;
    return 32u;
}

S1_INLINE uint32_t s1_node_slab_cls(uint64_t meta) {
    uint32_t kind = (uint32_t)(meta & 7u);
    if (kind == S1_KIND_BOX) {
        uint32_t nw = (uint32_t)((meta >> 3) & 0xFFFu);
        return (nw >= 1u && nw < S1_NODE_SLAB_CLASSES) ? nw : 0u;
    }
    if (kind == S1_KIND_PAIR) return 2u;
    if (kind == S1_KIND_ARR) return (uint32_t)(sizeof(S1Arr) / 8u);
    if (kind == S1_KIND_MAP_NODE) return (uint32_t)(sizeof(S1MapNode) / 8u);
    if (kind == S1_KIND_STR) {
        uint32_t aux = (uint32_t)((meta >> 3) & 0xFFFu);
        if (aux == 0u || aux == S1_AUX_BIGINT) {
            uint32_t scls = (uint32_t)(meta >> 16);
            return (scls >= 1u && scls < S1_NODE_SLAB_CLASSES) ? scls : 0u;
        }
        if (aux == S1_AUX_RAT) return (uint32_t)(sizeof(S1Rat) / 8u);
        return 0u;
    }
    if (kind == S1_KIND_ARR_INNER) {
        uint32_t aux = (uint32_t)((meta >> 3) & 0xFFFu);
        return (aux & S1_ARR_AUX_WIDE_TRIE) != 0u ? S1_WINNER_N : (uint32_t)(sizeof(S1ArrNode) / 8u);
    }
    if (kind == S1_KIND_ARR_LEAF) {
        uint32_t aux = (uint32_t)((meta >> 3) & 0xFFFu);
        return (aux & S1_ARR_AUX_WIDE_TRIE) != 0u ? 0u : (uint32_t)(sizeof(S1ArrNode) / 8u);
    }
    return 0u;
}

S1_INLINE int s1_buf_slab_cap_ok(int64_t cap) {
    return ((uint64_t)cap - 4u) <= (S1_BUF_SLAB_MAX_CAP - 4u);
}

S1_INLINE uint64_t s1_buf_slab_bi_unchecked(int64_t cap) {
#if S1_X86_64_GNU_ASM
    uint64_t r;
    __asm__("bsf %1, %0" : "=r"(r) : "r"((uint64_t)cap));
    return r;
#else
    return (uint64_t)__builtin_ctzll((uint64_t)cap);
#endif
}

static S1_NOINLINE int64_t *s1_flat_buf_alloc_slow(int64_t cap) {
    if (g_s1_rt_strict < 0) s1_rt_strict_init_slow();
    if ((uint64_t)cap > SIZE_MAX / sizeof(int64_t)) s1_oom_abort("s1_flat_buf_alloc_slow");
    int64_t *data = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    if (data == NULL) s1_oom_abort("s1_flat_buf_alloc_slow");
    g_s1_alloc_bytes += (int64_t)((size_t)cap * sizeof(int64_t));
    return data;
}

S1_INLINE int64_t *s1_flat_buf_alloc(int64_t cap) {
    if (__builtin_expect(s1_buf_slab_cap_ok(cap), 1)) {
        uint64_t bi = s1_buf_slab_bi_unchecked(cap);
        void *p = s1_buf_cache_pop(&g_s1_buf_hot[bi], &g_s1_buf_slab[bi]);
        if (__builtin_expect(p != NULL, 1)) return (int64_t *)p;
    }
    return s1_flat_buf_alloc_slow(cap);
}

static S1_NOINLINE void s1_flat_buf_free_slow(int64_t *data, int64_t cap) {
    if (g_s1_rt_strict < 0) s1_rt_strict_init_slow();
    if (g_s1_rt_strict == 1 && cap > 0) {
        memset(data, 0xDD, (size_t)cap * sizeof(int64_t));
    }
    if (s1_buf_slab_cap_ok(cap)) {
        if (g_s1_rt_strict == 1 && (((uint64_t)cap & ((uint64_t)cap - 1u)) != 0u)) {
            s1_strict_trap("s1_flat_buf_free", "non-power-of-two buffer cap", (uintptr_t)data, (uint64_t)cap);
        }
        uint64_t bi = s1_buf_slab_bi_unchecked(cap);
        if (s1_buf_cache_push(&g_s1_buf_hot[bi], &g_s1_buf_slab[bi], (void *)data)) return;
    }
    free(data);
}

S1_INLINE void s1_flat_buf_free(int64_t *data, int64_t cap) {
    if (data == NULL) return;
    if (__builtin_expect(g_s1_rt_strict_nz == 0u && s1_buf_slab_cap_ok(cap), 1)) {
        uint64_t bi = s1_buf_slab_bi_unchecked(cap);
        if (__builtin_expect(s1_buf_cache_push(&g_s1_buf_hot[bi], &g_s1_buf_slab[bi], (void *)data), 1)) {
            return;
        }
    }
    s1_flat_buf_free_slow(data, cap);
}

static inline S1ArrNode *s1_arr_root(const S1Arr *a) { return (S1ArrNode *)(a->u.t.rs); }

static int64_t *g_nf_streams = NULL;
static size_t g_nf_streams_len = 0u;
static size_t g_nf_streams_cap = 0u;

static void s1_nf_stream_track(int64_t p) {
    if (p == 0) return;
    if (g_nf_streams_len == g_nf_streams_cap) {
        size_t ncap = g_nf_streams_cap == 0u ? 16u : g_nf_streams_cap * 2u;
        int64_t *nt = (int64_t *)realloc(g_nf_streams, ncap * sizeof(int64_t));
        if (!nt) return;
        g_nf_streams = nt;
        g_nf_streams_cap = ncap;
    }
    g_nf_streams[g_nf_streams_len++] = p;
    g_s1_slow_flags |= 4u;
    s1_sync_fast_floors();
}

static void s1_nf_stream_untrack(int64_t p) {
    for (size_t i = 0u; i < g_nf_streams_len; ++i) {
        if (g_nf_streams[i] == p) {
            g_nf_streams[i] = g_nf_streams[--g_nf_streams_len];
            if (g_nf_streams_len == 0u) {
                g_s1_slow_flags &= (uint8_t)~4u;
                s1_sync_fast_floors();
            }
            return;
        }
    }
}

static S1_NOINLINE void s1_oom_abort(const char *ctx) {
    fprintf(stderr, "zed-s1-rt: out of memory in %s\n", ctx);
    fflush(stdout);
    fflush(stderr);
    abort();
}

static S1_NOINLINE void s1_rt_fatal(const char *ctx, const char *msg) {
    fprintf(stderr, "zed-s1-rt: fatal error in %s: %s\n", ctx, msg);
    fflush(stdout);
    fflush(stderr);
    abort();
}

static void s1_rc_atexit(void) {
    if (g_s1_stdin_lines_cached) {
        int64_t sc = g_s1_stdin_lines_cache;
        g_s1_stdin_lines_cache = 0;
        g_s1_stdin_lines_cached = 0;
        if (sc != 0) s1_rc_drop(sc);
    }
    if (g_s1_self_exe_heap != NULL) {
        free(g_s1_self_exe_heap);
        g_s1_self_exe_heap = NULL;
    }
    if (g_inv_cache != NULL) {
        for (size_t i = 0u; i < g_inv_cache_len; ++i) {
            int64_t iv = g_inv_cache[i].inv;
            if (iv != 0) {
                g_inv_cache[i].inv = 0;
                s1_rc_drop(iv);
            }
        }
        free(g_inv_cache);
        g_inv_cache = NULL;
        g_inv_cache_len = 0u;
        g_inv_cache_cap = 0u;
    }
    memset(g_const_cache_imm, 0, sizeof(g_const_cache_imm));
    g_const_fast_cap = 0u;
    g_const_first_slow_slot = S1_CONST_IMM_CAP;
    if (g_const_cache != NULL) {
        for (size_t i = 0u; i < g_const_cache_cap; ++i) {
            int64_t v = g_const_cache[i];
            if (v != 0) {
                g_const_cache[i] = 0;
                s1_rc_drop(v);
            }
        }
        free(g_const_cache);
        g_const_cache = NULL;
        g_const_cache_cap = 0u;
    }
    free(g_drop_stk);
    g_drop_stk = NULL;
    g_drop_stk_cap = 0u;
    g_bi_inline1.hdr.rc = 0u;
    g_bi_inline1.magic = 0u;
    g_bi_slot1 = NULL;
    g_bi_slot1_handle = (int64_t)S1_BI_TAG_VAL;
    g_bi_slot1_lo = 0ULL;
    g_bi_slot1_used = 0u;
    g_bi_next_slot = 2u;
    free(g_bi_slots);
    g_bi_slots = NULL;
    g_bi_slots_cap = 0u;
    free(g_bi_free);
    g_bi_free = NULL;
    g_bi_free_len = 0u;
    g_bi_free_cap = 0u;
    if (g_nf_streams != NULL) {
        while (g_nf_streams_len > 0u) {
            int64_t p = g_nf_streams[--g_nf_streams_len];
            if (p != 0) s1_rc_drop(p);
        }
        free(g_nf_streams);
        g_nf_streams = NULL;
        g_nf_streams_cap = 0u;
        g_s1_slow_flags &= (uint8_t)~4u;
        s1_sync_fast_floors();
    }
    if (g_const_immortal != NULL) {
        for (size_t i = 0u; i < g_const_immortal_len; ++i) {
            int64_t v = g_const_immortal[i];
            if (v != 0) {
                g_const_immortal[i] = 0;
                s1_hdr((void *)(uintptr_t)v)->rc = 1u;
                s1_rc_drop(v);
            }
        }
        free(g_const_immortal);
        g_const_immortal = NULL;
        g_const_immortal_len = 0u;
        g_const_immortal_cap = 0u;
    }
    for (size_t i = 0u; i < S1_QUARANTINE_CAP; ++i) {
        if (g_strict_quarantine[i] != NULL) {
            free(g_strict_quarantine[i]);
            g_strict_quarantine[i] = NULL;
        }
    }
    g_strict_q_idx = 0u;
    for (uint32_t c = 1u; c < S1_NODE_SLAB_CLASSES; ++c) {
        if (g_s1_node_hot[c] != NULL) {
            void *p = g_s1_node_hot[c];
            if (g_s1_rt_strict == 1) free(((S1StrictHdr *)p) - 1);
            else s1_free_backing_nostrict(p);
            g_s1_live_objects -= 1;
            g_s1_node_hot[c] = NULL;
        }
        void *cur = g_s1_node_slab[c].head;
        while (cur != NULL) {
            S1RcHdr *ch = s1_hdr(cur);
            void *nxt = *(void **)ch;
            if (g_s1_rt_strict == 1) free(((S1StrictHdr *)cur) - 1);
            else s1_free_backing_nostrict(cur);
            g_s1_live_objects -= 1;
            cur = nxt;
        }
        g_s1_node_slab[c].head = NULL;
        g_s1_node_slab[c].rem = S1_NODE_SLAB_CAP;
    }
    for (uint32_t b = S1_BUF_SLAB_RAW_MIN; b < S1_BUF_SLAB_RAW_LEN; ++b) {
        if (g_s1_buf_hot[b] != NULL) {
            free(g_s1_buf_hot[b]);
            g_s1_buf_hot[b] = NULL;
        }
        void *cur = g_s1_buf_slab[b].head;
        while (cur != NULL) {
            void *nxt = *(void **)cur;
            free(cur);
            cur = nxt;
        }
        g_s1_buf_slab[b].head = NULL;
        g_s1_buf_slab[b].rem = g_s1_buf_slab_caps[b];
        if (g_s1_farr_hot[b] != NULL) {
            S1Arr *ar = (S1Arr *)g_s1_farr_hot[b];
            free(ar->u.f.data);
            if (g_s1_rt_strict == 1) free(((S1StrictHdr *)ar) - 1);
            else s1_free_backing_nostrict(ar);
            g_s1_live_objects -= 1;
            g_s1_farr_hot[b] = NULL;
        }
        void *fcur = g_s1_farr_slab[b].head;
        while (fcur != NULL) {
            S1Arr *ar = (S1Arr *)fcur;
            S1RcHdr *fh = s1_hdr(ar);
            void *nxt = *(void **)fh;
            free(ar->u.f.data);
            if (g_s1_rt_strict == 1) free(((S1StrictHdr *)ar) - 1);
            else s1_free_backing_nostrict(ar);
            g_s1_live_objects -= 1;
            fcur = nxt;
        }
        g_s1_farr_slab[b].head = NULL;
        g_s1_farr_slab[b].rem = g_s1_buf_slab_caps[b];
    }
    if (g_s1_wleaf_hot != NULL) {
        void *p = g_s1_wleaf_hot;
        if (g_s1_rt_strict == 1) free(((S1StrictHdr *)p) - 1);
        else s1_free_backing_nostrict(p);
        g_s1_live_objects -= 1;
        g_s1_wleaf_hot = NULL;
    }
    {
        void *wcur = g_s1_wleaf_slab.head;
        while (wcur != NULL) {
            S1RcHdr *wh = s1_hdr(wcur);
            void *nxt = *(void **)wh;
            if (g_s1_rt_strict == 1) free(((S1StrictHdr *)wcur) - 1);
            else s1_free_backing_nostrict(wcur);
            g_s1_live_objects -= 1;
            wcur = nxt;
        }
        g_s1_wleaf_slab.head = NULL;
        g_s1_wleaf_slab.rem = S1_WLEAF_SLAB_CAP;
    }
    g_s1_ro_ascii_ptr = NULL;
    g_s1_ro_ascii_val = 0;
    s1_chunk_atexit_free();
    s1_rodata_atexit_free();
    free(g_s1_alloc_set);
    g_s1_alloc_set = NULL;
    g_s1_alloc_set_cap = 0u;
    g_s1_alloc_set_live = 0u;
    g_s1_alloc_set_used = 0u;
    g_s1_heap_min = UINTPTR_MAX;
    g_s1_heap_max = 0u;
#ifdef __linux__
    s1_pmu_atexit_close();
#endif
    s1_memo1_atexit_free();
    const char *v = getenv("ZED_S1_VERIFY_LIVE_ZERO");
    if (v != NULL && v[0] == '1' && g_s1_live_objects != 0) {
        fprintf(stderr, "zed-s1-rc: leak detected: g_s1_live_objects=%lld\n", (long long)g_s1_live_objects);
        fflush(stdout);
        fflush(stderr);
        _exit(86);
    }
}

static inline int64_t s1_exact_live_objects(void) {
    int64_t live = g_s1_live_objects;
    for (uint32_t c = 1u; c < S1_NODE_SLAB_CLASSES; ++c) {
        if (g_s1_node_hot[c] != NULL) live -= 1;
        live -= (int64_t)(S1_NODE_SLAB_CAP - g_s1_node_slab[c].rem);
    }
    for (uint32_t b = S1_BUF_SLAB_RAW_MIN; b < S1_BUF_SLAB_RAW_LEN; ++b) {
        if (g_s1_farr_hot[b] != NULL) live -= 1;
        live -= (int64_t)(g_s1_buf_slab_caps[b] - g_s1_farr_slab[b].rem);
    }
    if (g_s1_wleaf_hot != NULL) live -= 1;
    live -= (int64_t)(S1_WLEAF_SLAB_CAP - g_s1_wleaf_slab.rem);
    return live;
}

static S1_NOINLINE void *s1_rc_alloc_raw_slow(size_t payload_bytes, uint64_t meta) {
    if (__builtin_expect(g_s1_rt_strict < 0, 0)) s1_rt_strict_init_slow();
    if (__builtin_expect(g_s1_rt_strict == 1, 0)) {
        if (payload_bytes > SIZE_MAX - sizeof(S1StrictHdr)) s1_oom_abort("s1_rc_alloc_raw_slow");
        S1StrictHdr *sh = (S1StrictHdr *)malloc(sizeof(S1StrictHdr) + payload_bytes);
        if (sh == NULL) s1_oom_abort("s1_rc_alloc_raw_slow");
        sh->magic = S1_STRICT_MAGIC;
        sh->payload_bytes = (uint64_t)payload_bytes;
        sh->hdr.rc = 1u;
        sh->hdr.meta = meta;
        g_s1_live_objects += 1;
        g_s1_alloc_bytes += (int64_t)(sizeof(S1StrictHdr) + payload_bytes);
        void *res_s = (void *)(&sh->hdr + 1);
        s1_alloc_set_insert(res_s);
        return res_s;
    }
    if (payload_bytes > SIZE_MAX - sizeof(S1RcHdr)) s1_oom_abort("s1_rc_alloc_raw_slow");
    size_t total = sizeof(S1RcHdr) + payload_bytes;
    int cls = s1_chunk_cls_for(total);
    if (__builtin_expect(cls >= 0, 1)) {
        return s1_chunk_alloc_cls((uint32_t)cls, meta);
    }
    S1RcHdr *h = (S1RcHdr *)malloc(total);
    if (h == NULL) s1_oom_abort("s1_rc_alloc_raw_slow");
    h->rc = 1u;
    h->meta = meta;
    g_s1_live_objects += 1;
    g_s1_alloc_bytes += (int64_t)total;
    void *res = (void *)(h + 1);
    s1_alloc_set_insert(res);
    return res;
}

S1_INLINE void *s1_slab_alloc_cls(uint32_t cls, uint64_t meta) {
    void *p = s1_cache_pop(&g_s1_node_hot[cls], &g_s1_node_slab[cls]);
    if (__builtin_expect(p != NULL, 1)) {
        s1_hdr(p)->meta = meta;
        return p;
    }
    return s1_rc_alloc_raw_slow((size_t)cls * 8u, meta);
}

static void *s1_rc_alloc_raw(size_t payload_bytes, uint64_t meta) {
    uint32_t cls = s1_node_slab_cls(meta);
    if (__builtin_expect(cls != 0u && payload_bytes == (size_t)cls * 8u, 1)) {
        return s1_slab_alloc_cls(cls, meta);
    }
    return s1_rc_alloc_raw_slow(payload_bytes, meta);
}

static S1_NOINLINE void s1_rc_free_node_slow(void *p) {
    if (__builtin_expect(p == (void *)&g_bi_inline1.sign, 0)) {
        g_bi_inline1.hdr.rc = 0u;
        g_bi_inline1.slot = 1u;
        g_bi_inline1.magic = 0u;
        return;
    }
    g_s1_live_objects -= 1;
    if (__builtin_expect(g_s1_rt_strict < 0, 0)) s1_rt_strict_init_slow();
    if (__builtin_expect(g_s1_rt_strict == 1, 0)) {
        s1_alloc_set_remove(p);
        S1StrictHdr *sh = ((S1StrictHdr *)p) - 1;
        if (sh->magic != S1_STRICT_MAGIC) {
            s1_strict_trap("s1_rc_free_node", "corrupt header magic on free", (uintptr_t)p, sh->magic);
        }
        sh->magic = S1_STRICT_TOMBSTONE;
        sh->hdr.rc = 0u;
        if (sh->payload_bytes > 0u) {
            memset(p, 0xDD, (size_t)sh->payload_bytes);
        }
        if (g_strict_quarantine[g_strict_q_idx] != NULL) {
            free(g_strict_quarantine[g_strict_q_idx]);
        }
        g_strict_quarantine[g_strict_q_idx] = sh;
        g_strict_q_idx = (g_strict_q_idx + 1u) & (S1_QUARANTINE_CAP - 1u);
        return;
    }
    s1_free_backing_nostrict(p);
}

static S1_NOINLINE void s1_rc_free_node_cls_strict(void *p, uint32_t cls) {
    if (g_s1_rt_strict < 0) s1_rt_strict_init_slow();
    if (g_s1_rt_strict == 1 && (cls - 1u) < (S1_NODE_SLAB_CLASSES - 1u)) {
        S1StrictHdr *sh = ((S1StrictHdr *)p) - 1;
        if (sh->magic != S1_STRICT_MAGIC) {
            s1_strict_trap("s1_rc_free_node_cls", "corrupt header magic on slab free", (uintptr_t)p, sh->magic);
        }
        if (sh->payload_bytes != (uint64_t)cls * 8u) {
            s1_strict_trap("s1_rc_free_node_cls", "slab size class mismatch", (uintptr_t)p,
                           ((uint64_t)cls << 32) | (sh->payload_bytes & 0xFFFFFFFFULL));
        }
        if (cls >= 2u && g_s1_node_hot[cls] == p) {
            s1_strict_trap("s1_rc_free_node_cls", "double-free into hot slot", (uintptr_t)p, (uint64_t)cls);
        }
        memset(p, 0xDD, (size_t)cls * 8u);
        if (s1_node_cache_push_norm(cls, p, 1)) return;
    }
    s1_rc_free_node_slow(p);
}

S1_INLINE void s1_rc_free_node_cls(void *p, uint32_t cls) {
    if (__builtin_expect(
            g_s1_rt_strict_nz == 0u && (cls - 1u) < (S1_NODE_SLAB_CLASSES - 1u),
            1)) {
        if (__builtin_expect(s1_node_cache_push_norm(cls, p, 1), 1)) return;
    }
    s1_rc_free_node_cls_strict(p, cls);
}

static S1_NOINLINE void s1_wleaf_strict_check_pop(const void *p) {
    const S1StrictHdr *sh = ((const S1StrictHdr *)p) - 1;
    if (sh->magic != S1_STRICT_MAGIC) {
        s1_strict_trap("s1_wleaf_alloc", "corrupt magic on wleaf pop", (uintptr_t)p, sh->magic);
    }
    if (sh->payload_bytes != (uint64_t)(S1_WLEAF_N * sizeof(int64_t))) {
        s1_strict_trap("s1_wleaf_alloc", "corrupt payload_bytes on wleaf pop", (uintptr_t)p, sh->payload_bytes);
    }
    if (sh->hdr.rc != 1u) {
        s1_strict_trap("s1_wleaf_alloc", "expected rc==1 on wleaf pop", (uintptr_t)p, sh->hdr.rc);
    }
}

S1_INLINE int64_t *s1_wleaf_alloc(uint32_t used) {
    uint64_t meta = s1_meta_pack(S1_KIND_ARR_LEAF, S1_ARR_AUX_WIDE_TRIE, (uint64_t)used);
    void *p = s1_cache_pop(&g_s1_wleaf_hot, &g_s1_wleaf_slab);
    if (__builtin_expect(p != NULL, 1)) {
        if (__builtin_expect(g_s1_rt_strict_nz != 0u, 0) && g_s1_rt_strict == 1) s1_wleaf_strict_check_pop(p);
        s1_hdr(p)->meta = meta;
        return (int64_t *)p;
    }
    return (int64_t *)s1_rc_alloc_raw_slow(S1_WLEAF_N * sizeof(int64_t), meta);
}

static S1_NOINLINE void s1_wleaf_free_strict(void *p) {
    if (g_s1_rt_strict < 0) s1_rt_strict_init_slow();
    if (g_s1_rt_strict == 1) {
        S1StrictHdr *sh = ((S1StrictHdr *)p) - 1;
        if (sh->magic != S1_STRICT_MAGIC) {
            s1_strict_trap("s1_wleaf_free", "corrupt magic on wleaf free", (uintptr_t)p, sh->magic);
        }
        if (sh->payload_bytes != (uint64_t)(S1_WLEAF_N * sizeof(int64_t))) {
            s1_strict_trap("s1_wleaf_free", "payload_bytes mismatch on wleaf free", (uintptr_t)p, sh->payload_bytes);
        }
        if (g_s1_wleaf_hot == p) {
            s1_strict_trap("s1_wleaf_free", "double-free into wleaf hot slot", (uintptr_t)p, 0u);
        }
        memset(p, 0xDD, S1_WLEAF_N * sizeof(int64_t));
        if (g_s1_wleaf_hot == NULL) {
            sh->hdr.rc = 1u;
            sh->hdr.meta = s1_meta_pack(S1_KIND_ARR_LEAF, S1_ARR_AUX_WIDE_TRIE, 0u);
            g_s1_wleaf_hot = p;
            return;
        }
        if (s1_slab_push(&g_s1_wleaf_slab, p)) return;
    }
    s1_rc_free_node_slow(p);
}

S1_INLINE void s1_wleaf_free_nostrict(void *p, S1RcHdr *h) {
    (void)h;
    if (__builtin_expect(s1_cache_push_rc1(&g_s1_wleaf_hot, &g_s1_wleaf_slab, p), 1)) return;
    s1_rc_free_node_slow(p);
}

S1_INLINE void s1_wleaf_free_any(void *p) {
    if (__builtin_expect(g_s1_rt_strict_nz == 0u, 1)) {
        s1_wleaf_free_nostrict(p, s1_hdr(p));
        return;
    }
    s1_wleaf_free_strict(p);
}

S1_INLINE void s1_rc_free_node(void *p) {
    S1RcHdr *h = s1_hdr(p);
    uint64_t meta = h->meta;
    if (__builtin_expect((meta & (7u | S1_ARR_META_WIDE_TRIE)) == (S1_KIND_ARR_LEAF | S1_ARR_META_WIDE_TRIE), 0)) {
        s1_wleaf_free_any(p);
        return;
    }
    uint32_t cls = s1_node_slab_cls(meta);
    s1_rc_free_node_cls(p, cls);
}

/* Precondition: g_s1_rt_strict == 0 AND s1_hdr(p)->rc == 1u. */
S1_INLINE void s1_rc_free_node_cls_nostrict(
    void *p,
    S1RcHdr *h,
    uint32_t cls
) {
    (void)h;
    if (__builtin_expect((cls - 1u) < (S1_NODE_SLAB_CLASSES - 1u), 1)) {
        if (__builtin_expect(s1_node_cache_push_norm(cls, p, 0), 1)) return;
    }
    s1_rc_free_node_slow(p);
}

/* Precondition: g_s1_rt_strict == 0, s1_hdr(p)->rc == 1u, AND p is S1_KIND_BOX of `cls` words (low16/hi16 meta ready). */
S1_INLINE void s1_rc_free_box_cls_nostrict(
    void *p,
    S1RcHdr *h,
    uint32_t cls
) {
    (void)h;
    if (__builtin_expect((cls - 2u) < (S1_NODE_SLAB_CLASSES - 2u), 1)) {
        if (__builtin_expect(s1_cache_push(&g_s1_node_hot[cls], &g_s1_node_slab[cls], p), 1)) return;
    } else if (cls == 1u) {
        if (__builtin_expect(s1_slab_push(&g_s1_node_slab[1u], p), 1)) return;
    }
    s1_rc_free_node_slow(p);
}

/* Precondition: g_s1_slow_flags == 0u, ch->rc == 1u, and ch->meta == (S1_KIND_ARR | S1_ARR_META_FLAT) EXACTLY.
 * Invariant: whenever `ar->u.f.cap >= 4` (`s1_buf_slab_cap_ok(cap)`), `ar->u.f.data != NULL` (verified in strict mode). */
S1_INLINE int s1_try_free_farr_nostrict(S1Arr *ar, S1RcHdr *ch) {
    (void)ch;
    int64_t cap = ar->u.f.cap;
    if (__builtin_expect(s1_buf_slab_cap_ok(cap), 1)) {
        uint64_t bi = s1_buf_slab_bi_unchecked(cap);
        return s1_cache_push(&g_s1_farr_hot[bi], &g_s1_farr_slab[bi], (void *)ar);
    }
    if (ar->u.f.data == NULL) {
        return s1_node_cache_push_norm((uint32_t)(sizeof(S1Arr) / 8u), (void *)ar, 0);
    }
    return 0;
}

/* Strict- and non-strict-safe pre-paired farr caching after all children of `ar` have been dropped.
 * Explicitly resets `ch->meta = (S1_KIND_ARR | S1_ARR_META_FLAT)` and `ch->rc = 1u` (hot) so every
 * cached farr satisfies the exact `0x4001` scalar flat-array invariant in BOTH strict and non-strict modes. */
static int s1_try_free_farr_any(S1Arr *ar, S1RcHdr *ch) {
    int64_t *data = ar->u.f.data;
    int64_t cap = ar->u.f.cap;
    if (data == NULL || !s1_buf_slab_cap_ok(cap)) return 0;
    uint64_t bi = s1_buf_slab_bi_unchecked(cap);
    if (__builtin_expect(g_s1_rt_strict == 1, 0)) {
        S1StrictHdr *sh = ((S1StrictHdr *)ar) - 1;
        if (sh->magic != S1_STRICT_MAGIC) {
            s1_strict_trap("s1_try_free_farr_any", "corrupt header magic on farr cache", (uintptr_t)ar, sh->magic);
        }
        if (sh->payload_bytes != sizeof(S1Arr)) {
            s1_strict_trap("s1_try_free_farr_any", "wrong payload_bytes for S1Arr", (uintptr_t)ar, sh->payload_bytes);
        }
        if ((((uint64_t)cap & ((uint64_t)cap - 1u)) != 0u) || cap != (int64_t)(1ULL << bi)) {
            s1_strict_trap("s1_try_free_farr_any", "corrupt farr cap", (uintptr_t)ar, (uint64_t)cap);
        }
        if (g_s1_farr_hot[bi] == (void *)ar) {
            s1_strict_trap("s1_try_free_farr_any", "double-free into farr hot slot", (uintptr_t)ar, bi);
        }
        memset(data, 0xDD, (size_t)cap * sizeof(int64_t));
    }
    ch->meta = (uint64_t)S1_KIND_ARR | S1_ARR_META_FLAT;
    return s1_cache_push_rc1(&g_s1_farr_hot[bi], &g_s1_farr_slab[bi], (void *)ar);
}

static S1_NOINLINE void s1_strict_audit_farr_pop(const S1Arr *a, int64_t expected_cap) {
    const S1StrictHdr *sh = ((const S1StrictHdr *)a) - 1;
    if (sh->magic != S1_STRICT_MAGIC) {
        s1_strict_trap("s1_farr_pop", "corrupt magic on farr pop", (uintptr_t)a, sh->magic);
    }
    if (sh->payload_bytes != sizeof(S1Arr)) {
        s1_strict_trap("s1_farr_pop", "corrupt payload_bytes on farr pop", (uintptr_t)a, sh->payload_bytes);
    }
    if (sh->hdr.rc != 1u) {
        s1_strict_trap("s1_farr_pop", "expected rc==1 on farr pop", (uintptr_t)a, sh->hdr.rc);
    }
    if (sh->hdr.meta != ((uint64_t)S1_KIND_ARR | S1_ARR_META_FLAT)) {
        s1_strict_trap("s1_farr_pop", "stale non-scalar meta on farr pop", (uintptr_t)a, sh->hdr.meta);
    }
    if (a->u.f.data == NULL || a->u.f.cap != expected_cap) {
        s1_strict_trap("s1_farr_pop", "corrupt data/cap on farr pop", (uintptr_t)a, (uint64_t)a->u.f.cap);
    }
}

/* Precondition: g_s1_slow_flags == 0u AND ch->rc == 1u. */
S1_INLINE int s1_try_free_leaf_nostrict(void *cp, S1RcHdr *ch) {
    uint64_t cm = ch->meta;
    if (__builtin_expect(cm == (S1_KIND_ARR | S1_ARR_META_FLAT), 1)) {
        return s1_try_free_farr_nostrict((S1Arr *)cp, ch);
    }
    uint64_t bd = cm - 21ULL;
    if ((bd & ~0xF8ULL) == 0ULL) {
        return s1_cache_push(s1_node_hot_slot_from_bd2(bd), s1_node_slab_from_bd2(bd), cp);
    }
    uint32_t ck = (uint32_t)(cm & 7u);
    uint32_t ca = (uint32_t)((cm >> 3) & 0xFFFu);
    if (ck == S1_KIND_STR && ca == 0u) {
        uint32_t scls = (uint32_t)(cm >> 16);
        if ((scls - 2u) < (S1_NODE_SLAB_CLASSES - 2u)) {
            return s1_node_cache_push_norm(scls, cp, 0);
        }
        return 0;
    }
    if (ck == S1_KIND_PAIR && ca == S1_PAIR_NONE) {
        return s1_node_cache_push_norm(2u, cp, 0);
    }
    if (ck == S1_KIND_ARR && (ca & (S1_ARR_AUX_FLAT | S1_ARR_AUX_WIDE_TRIE | S1_ARR_AUX_PACKED_F32 | 1u)) == 0u
        && ((const S1Arr *)cp)->len <= 2) {
        return s1_node_cache_push_norm((uint32_t)(sizeof(S1Arr) / 8u), cp, 0);
    }
    if (ck == S1_KIND_ARR_LEAF && (ca & 1u) == 0u) {
        if ((ca & S1_ARR_AUX_WIDE_TRIE) != 0u) {
            return s1_cache_push(&g_s1_wleaf_hot, &g_s1_wleaf_slab, cp);
        }
        return s1_node_cache_push_norm((uint32_t)(sizeof(S1ArrNode) / 8u), cp, 0);
    }
    return 0;
}

int64_t s1_rc_live_objects(void) { return s1_exact_live_objects(); }

static inline int s1_const_is_immortal_leaf(const S1RcHdr *h) {
    if (h->rc == S1_RC_IMMORTAL) return 0;
    uint32_t k = s1_hdr_kind(h);
    uint32_t a = s1_hdr_aux(h);
    if (k == S1_KIND_ARR) return (a & (S1_ARR_AUX_FLAT | 1u)) == S1_ARR_AUX_FLAT;
    if (k == S1_KIND_STR) return a == 0u;
    if (k == S1_KIND_BOX) return (h->meta >> 16) == 0u;
    if (k == S1_KIND_PAIR) return a == S1_PAIR_NONE;
    return 0;
}

/* Lazy once-per-process memoization cache for non-scalar top-level constant getters (`__const_*`). */
static S1_NOINLINE int64_t s1_const_cache_get_slow(int64_t slot) {
    if ((uint64_t)slot < S1_CONST_IMM_CAP) {
        int64_t iv = g_const_cache_imm[(size_t)slot];
        if (iv != 0) return iv;
    }
    if ((uint64_t)slot >= (uint64_t)g_const_cache_cap) return 0;
    int64_t v = g_const_cache[(size_t)slot];
    if (v != 0) {
        if (g_s1_rt_strict_nz == 0u) {
            S1RcHdr *h = s1_hdr((void *)(uintptr_t)v);
            if (h->rc != S1_RC_IMMORTAL) h->rc += 1u;
        } else {
            s1_rc_dup(v);
        }
    }
    return v;
}

int64_t s1_const_cache_get(int64_t slot) {
    if (__builtin_expect((uint64_t)slot < g_const_fast_cap, 1)) {
        return g_const_cache_imm[(size_t)slot];
    }
    return s1_const_cache_get_slow(slot);
}

int64_t s1_const_cache_put(int64_t slot, int64_t val) {
    if (val == 0 || slot < 0) return val;
    if (g_s1_rt_strict < 0) s1_rt_strict_init_slow();
    if (!g_atexit_reg) { g_atexit_reg = 1; atexit(s1_rc_atexit); }
    size_t s = (size_t)slot;
    if (s >= g_const_cache_cap) {
        size_t ncap = g_const_cache_cap == 0u ? 256u : g_const_cache_cap;
        while (ncap <= s) {
            if (ncap > SIZE_MAX / 2u) s1_oom_abort("s1_const_cache_put");
            ncap *= 2u;
        }
        int64_t *nc = (int64_t *)realloc(g_const_cache, ncap * sizeof(int64_t));
        if (nc == NULL) s1_oom_abort("s1_const_cache_store");
        memset(nc + g_const_cache_cap, 0, (ncap - g_const_cache_cap) * sizeof(int64_t));
        g_const_cache = nc;
        g_const_cache_cap = ncap;
    }
    if (g_const_cache[s] == 0) {
        if (g_s1_bigint_active == 0 && g_nf_streams_len == 0u && s1_is_heap_ptr(val)
            && s1_const_is_immortal_leaf(s1_chdr((const void *)(uintptr_t)val))) {
            if (g_const_immortal_len == g_const_immortal_cap) {
                size_t icap = g_const_immortal_cap == 0u ? 64u : g_const_immortal_cap * 2u;
                int64_t *ni = (int64_t *)realloc(g_const_immortal, icap * sizeof(int64_t));
                if (ni != NULL) { g_const_immortal = ni; g_const_immortal_cap = icap; }
            }
            if (g_const_immortal_len < g_const_immortal_cap) {
                s1_hdr((void *)(uintptr_t)val)->rc = S1_RC_IMMORTAL;
                g_const_immortal[g_const_immortal_len++] = val;
                g_const_cache[s] = val;
                if (s < S1_CONST_IMM_CAP) {
                    g_const_cache_imm[s] = val;
                    if (s < g_const_first_slow_slot && (uint64_t)(s + 1u) > g_const_fast_cap) {
                        g_const_fast_cap = (uint64_t)(s + 1u);
                    }
                }
                return val;
            }
        }
        s1_rc_dup(val);
        g_const_cache[s] = val;
        if (s < g_const_first_slow_slot) {
            g_const_first_slow_slot = s;
            if (g_const_fast_cap > (uint64_t)s) g_const_fast_cap = (uint64_t)s;
        }
        if (val > 4096) {
            S1RcHdr *mh = s1_hdr((void *)(uintptr_t)val);
            if (s1_hdr_kind(mh) == S1_KIND_MAP_NODE) {
                uint32_t maux = s1_hdr_aux(mh);
                mh->meta = s1_meta_pack(S1_KIND_MAP_NODE, maux | S1_MAP_FLAG_CONST_CACHED, s1_hdr_hi48(mh));
            }
        }
    }
    return val;
}

static S1_NOINLINE void s1_rc_dup_slow_mode(int64_t p_i64) {
    if (p_i64 == 0) return;
    if (s1_rt_strict_on()) s1_strict_audit_ptr(p_i64, "s1_rc_dup");
    S1RcHdr *h = s1_hdr((void *)(uintptr_t)p_i64);
    if (h->rc != S1_RC_IMMORTAL) h->rc += 1u;
}

void s1_rc_dup(int64_t p_i64) {
    if (__builtin_expect(p_i64 <= g_s1_strict_ptr_floor, 0)) { s1_rc_dup_slow_mode(p_i64); return; }
    S1RcHdr *h = s1_hdr((void *)(uintptr_t)p_i64);
#if S1_X86_64_GNU_ASM
    __asm__ goto(
        "cmpq $-1, %0\n\t"
        "je %l[dup_imm]\n\t"
        "addq $1, %0"
        :
        : "m"(h->rc)
        : "cc", "memory"
        : dup_imm
    );
dup_imm:;
#else
    if (__builtin_expect(h->rc != S1_RC_IMMORTAL, 1)) h->rc += 1u;
#endif
}

static S1_NOINLINE void s1_drop_stk_push_heap(
    void *cp,
    void **small_wl,
    size_t *sp,
    int *use_heap
) {
    if (!*use_heap) {
        if (g_drop_stk_cap < 256u) {
            void **ns = (void **)realloc(g_drop_stk, 256u * sizeof(void *));
            if (ns == NULL) s1_oom_abort("s1_drop_stk_push_heap");
            g_drop_stk = ns;
            g_drop_stk_cap = 256u;
        }
        memcpy(g_drop_stk, small_wl, 64u * sizeof(void *));
        *use_heap = 1;
    }
    if (*sp == g_drop_stk_cap) {
        if (g_drop_stk_cap > SIZE_MAX / (2u * sizeof(void *))) s1_oom_abort("s1_drop_stk_push_heap");
        size_t ncap = g_drop_stk_cap * 2u;
        void **ns = (void **)realloc(g_drop_stk, ncap * sizeof(void *));
        if (ns == NULL) s1_oom_abort("s1_drop_stk_push_heap");
        g_drop_stk = ns;
        g_drop_stk_cap = ncap;
    }
    g_drop_stk[(*sp)++] = cp;
}

static inline void s1_drop_push_child(
    int64_t child_i64,
    void **next_p,
    void **small_wl,
    size_t *sp,
    int *use_heap
) {
    if (child_i64 == 0) return;
    if (__builtin_expect(g_s1_rt_strict != 0, 0)) {
        if (s1_rt_strict_on()) s1_strict_audit_ptr(child_i64, "s1_drop_push_child");
    }
    void *cp = (void *)(uintptr_t)child_i64;
    S1RcHdr *ch = s1_hdr(cp);
    if (__builtin_expect(ch->rc == S1_RC_IMMORTAL, 0)) return;
    if (--ch->rc > 0u) return;
    /* Leaf child fast free: bypass iterative worklist push/pop for strings, scalar boxes, non-RC pairs/leaves. */
    uint64_t cm = ch->meta;
    uint32_t ck = (uint32_t)(cm & 7u);
    uint32_t ca = (uint32_t)((cm >> 3) & 0xFFFu);
    if (ck == S1_KIND_STR && (ca == 0u || (ca == S1_AUX_ISET && g_s1_bigint_active == 0))) {
        s1_rc_free_node_cls(cp, ca == 0u ? (uint32_t)(cm >> 16) : 0u);
        return;
    }
    if (__builtin_expect(g_s1_bigint_active == 0, 1)) {
        if (ck == S1_KIND_ARR && g_nf_streams_len == 0u) {
            if ((ca & S1_ARR_AUX_PACKED_F32) != 0u) {
                S1Arr *ar = (S1Arr *)cp;
                float *fdata = (float *)(void *)ar->u.f.data;
                if (fdata != NULL) {
                    if (__builtin_expect(g_s1_rt_strict == 1, 0) && ar->u.f.cap > 0) {
                        memset(fdata, 0xDD, (size_t)ar->u.f.cap * sizeof(float));
                    }
                    free(fdata);
                    ar->u.f.data = NULL;
                    ar->u.f.cap = 0;
                }
                s1_rc_free_node_cls(cp, (uint32_t)(sizeof(S1Arr) / 8u));
                return;
            }
            if ((ca & (S1_ARR_AUX_FLAT | 1u)) == S1_ARR_AUX_FLAT) {
                S1Arr *ar = (S1Arr *)cp;
                if (s1_try_free_farr_any(ar, ch)) return;
                int64_t *data = ar->u.f.data;
                if (data != NULL) {
                    s1_flat_buf_free(data, ar->u.f.cap);
                    ar->u.f.data = NULL;
                    ar->u.f.cap = 0;
                }
                s1_rc_free_node_cls(cp, (uint32_t)(sizeof(S1Arr) / 8u));
                return;
            }
        }
        if (ck == S1_KIND_BOX && (cm >> 16) == 0u) {
            s1_rc_free_node_cls(cp, ca);
            return;
        }
        if (ck == S1_KIND_PAIR && ca == S1_PAIR_NONE) {
            s1_rc_free_node_cls(cp, 2u);
            return;
        }
        if (ck == S1_KIND_ARR_LEAF && (ca & 1u) == 0u) {
            if ((ca & S1_ARR_AUX_WIDE_TRIE) != 0u) {
                s1_wleaf_free_any(cp);
            } else {
                s1_rc_free_node_cls(cp, (uint32_t)(sizeof(S1ArrNode) / 8u));
            }
            return;
        }
    }
    /* Single-child tail-loop fast path: hand first dead child directly to loop register without worklist push. */
    if (__builtin_expect(*next_p == NULL, 1)) {
        *next_p = cp;
        return;
    }
    if (__builtin_expect(!*use_heap && *sp < 64u, 1)) {
        small_wl[(*sp)++] = cp;
        return;
    }
    s1_drop_stk_push_heap(cp, small_wl, sp, use_heap);
}

static inline S1BigInt *s1_bi_lookup(int64_t v);
void s1_int_dup(int64_t v);
void s1_int_drop(int64_t v);

static inline void s1_dup_elem(int64_t v, uint32_t is_rc) {
    if (is_rc) s1_rc_dup(v);
    else if (g_s1_bigint_active != 0) s1_int_dup(v);
}

static inline void s1_drop_elem(int64_t v, uint32_t is_rc) {
    if (is_rc) s1_rc_drop(v);
    else if (g_s1_bigint_active != 0) s1_int_drop(v);
}

static inline void s1_drop_push_bi(
    int64_t v,
    void **next_p,
    void **small_wl,
    size_t *sp,
    int *use_heap
) {
    S1BigInt *bi = s1_bi_lookup(v);
    if (bi != NULL) s1_drop_push_child((int64_t)(uintptr_t)bi, next_p, small_wl, sp, use_heap);
}

/* Iterative O(1)-C-stack Perceus drop for non-leaf objects; kept noinline so leaf fast-path stays frameless.
 * Uses direct tail-loop handoff (`next`) for single-child chains + inline 64-entry stack worklist (`small_wl`)
 * before spilling to the heap worklist (`g_drop_stk`). */
static S1_NOINLINE void s1_rc_drop_iter(void *root_p) {
    void *small_wl[64];
    size_t sp = 0u;
    int use_heap = 0;
    void *p = root_p;
    for (;;) {
        void *next = NULL;
        S1RcHdr *h = s1_hdr(p);
        uint32_t kind = s1_hdr_kind(h);
        uint32_t aux = s1_hdr_aux(h);
        if (kind == S1_KIND_STR) {
            if (aux == S1_AUX_BIGINT) {
                s1_bi_unregister((S1BigInt *)p);
            } else if (aux == S1_AUX_RAT && g_s1_bigint_active != 0) {
                const S1Rat *r = (const S1Rat *)p;
                s1_drop_push_bi(r->num, &next, small_wl, &sp, &use_heap);
                s1_drop_push_bi(r->den, &next, small_wl, &sp, &use_heap);
            } else if (aux == S1_AUX_ISET && g_s1_bigint_active != 0) {
                const int64_t *iw = (const int64_t *)p;
                int64_t ilen = iw[0];
                for (int64_t i = 0; i < ilen * 2; ++i) {
                    s1_drop_push_bi(iw[1 + i], &next, small_wl, &sp, &use_heap);
                }
            }
        } else if (kind == S1_KIND_ARR) {
            if (g_nf_streams_len != 0u) s1_nf_stream_untrack((int64_t)(uintptr_t)p);
            S1Arr *a = (S1Arr *)p;
            if ((aux & S1_ARR_AUX_PACKED_F32) != 0u) {
                float *fdata = (float *)(void *)a->u.f.data;
                if (fdata != NULL) {
                    if (__builtin_expect(g_s1_rt_strict == 1, 0) && a->u.f.cap > 0) {
                        memset(fdata, 0xDD, (size_t)a->u.f.cap * sizeof(float));
                    }
                    free(fdata);
                    a->u.f.data = NULL;
                    a->u.f.cap = 0;
                }
            } else if ((aux & S1_ARR_AUX_FLAT) != 0u) {
                int64_t *data = a->u.f.data;
                if (data != NULL) {
                    if ((aux & S1_ARR_AUX_UNBOXED) != 0u) {
                        if (g_s1_bigint_active != 0) {
                            int64_t total_w = a->len * (int64_t)s1_hdr_hi48(h);
                            for (int64_t i = 0; i < total_w; ++i) {
                                s1_drop_push_bi(data[i], &next, small_wl, &sp, &use_heap);
                            }
                        }
                    } else {
                        int64_t len = a->len;
                        if ((aux & 1u) != 0u) {
                            for (int64_t i = 0; i < len; ++i) {
                                s1_drop_push_child(data[i], &next, small_wl, &sp, &use_heap);
                            }
                        } else if (g_s1_bigint_active != 0) {
                            for (int64_t i = 0; i < len; ++i) {
                                s1_drop_push_bi(data[i], &next, small_wl, &sp, &use_heap);
                            }
                        }
                    }
                    if (s1_try_free_farr_any(a, h)) goto next_item;
                    s1_flat_buf_free(data, a->u.f.cap);
                    a->u.f.data = NULL;
                    a->u.f.cap = 0;
                }
            } else if ((aux & S1_ARR_AUX_WIDE_TRIE) == 0u && a->len <= 2) {
                if ((aux & 1u) != 0u) {
                    if (a->len >= 1) s1_drop_push_child(a->u.inl[0], &next, small_wl, &sp, &use_heap);
                    if (a->len >= 2) s1_drop_push_child(a->u.inl[1], &next, small_wl, &sp, &use_heap);
                } else if (g_s1_bigint_active != 0) {
                    if (a->len >= 1) s1_drop_push_bi(a->u.inl[0], &next, small_wl, &sp, &use_heap);
                    if (a->len >= 2) s1_drop_push_bi(a->u.inl[1], &next, small_wl, &sp, &use_heap);
                }
            } else {
                s1_drop_push_child((int64_t)(uintptr_t)s1_arr_root(a), &next, small_wl, &sp, &use_heap);
                if ((aux & S1_ARR_AUX_WIDE_TRIE) == 0u) {
                    s1_drop_push_child((int64_t)(uintptr_t)a->u.t.tail, &next, small_wl, &sp, &use_heap);
                }
            }
        } else if (kind == S1_KIND_ARR_LEAF) {
            if ((aux & S1_ARR_AUX_WIDE_TRIE) != 0u) {
                if (g_s1_bigint_active != 0) {
                    const int64_t *slots = (const int64_t *)p;
                    uint32_t lim = (uint32_t)s1_hdr_hi48(h);
                    if (lim > S1_WLEAF_N) lim = S1_WLEAF_N;
                    for (uint32_t i = 0u; i < lim; ++i) {
                        s1_drop_push_bi(slots[i], &next, small_wl, &sp, &use_heap);
                    }
                }
            } else if ((aux & 1u) != 0u) {
                const S1ArrNode *n = (const S1ArrNode *)p;
                int64_t lim = n->used;
                if (lim > 8) lim = 8;
                for (int64_t i = 0; i < lim; ++i) {
                    s1_drop_push_child(n->slots[i], &next, small_wl, &sp, &use_heap);
                }
            } else if (g_s1_bigint_active != 0) {
                const S1ArrNode *n = (const S1ArrNode *)p;
                int64_t lim = n->used;
                if (lim > 8) lim = 8;
                for (int64_t i = 0; i < lim; ++i) {
                    s1_drop_push_bi(n->slots[i], &next, small_wl, &sp, &use_heap);
                }
            }
        } else if (kind == S1_KIND_ARR_INNER) {
            const int64_t *slots = (const int64_t *)p;
            int nslots = ((aux & S1_ARR_AUX_WIDE_TRIE) != 0u) ? (int)S1_WINNER_N : 8;
            for (int i = 0; i < nslots; ++i) {
                if (slots[i] != 0) s1_drop_push_child(slots[i], &next, small_wl, &sp, &use_heap);
            }
        } else if (kind == S1_KIND_MAP_NODE) {
            const S1MapNode *m = (const S1MapNode *)p;
            if ((aux & 1u) != 0u) s1_drop_push_child(m->key, &next, small_wl, &sp, &use_heap);
            else if (g_s1_bigint_active != 0) s1_drop_push_bi(m->key, &next, small_wl, &sp, &use_heap);
            if ((aux & 2u) != 0u) s1_drop_push_child(m->val, &next, small_wl, &sp, &use_heap);
            else if (g_s1_bigint_active != 0) s1_drop_push_bi(m->val, &next, small_wl, &sp, &use_heap);
            s1_drop_push_child((int64_t)(uintptr_t)m->left, &next, small_wl, &sp, &use_heap);
            s1_drop_push_child((int64_t)(uintptr_t)m->right, &next, small_wl, &sp, &use_heap);
        } else if (kind == S1_KIND_BOX) {
            uint64_t mask = s1_hdr_hi48(h);
            const int64_t *ws = (const int64_t *)p;
            if (g_s1_bigint_active == 0) {
                while (mask != 0u) {
                    uint32_t k = (uint32_t)__builtin_ctzll(mask);
                    mask &= mask - 1u;
                    s1_drop_push_child(ws[k], &next, small_wl, &sp, &use_heap);
                }
            } else {
                uint32_t nw = aux;
                for (uint32_t k = 0u; k < nw; ++k) {
                    if (s1_box_slot_is_rc(h, ws, k)) {
                        s1_drop_push_child(ws[k], &next, small_wl, &sp, &use_heap);
                    } else {
                        s1_drop_push_bi(ws[k], &next, small_wl, &sp, &use_heap);
                    }
                }
            }
        } else if (kind == S1_KIND_PAIR) {
            const int64_t *ws = (const int64_t *)p;
            int w0_rc = (aux == S1_PAIR_W0_RC || aux == S1_PAIR_BOTH_RC);
            int w1_rc = s1_pair_w1_is_rc(h, ws);
            if (w0_rc) s1_drop_push_child(ws[0], &next, small_wl, &sp, &use_heap);
            else if (g_s1_bigint_active != 0) s1_drop_push_bi(ws[0], &next, small_wl, &sp, &use_heap);
            if (w1_rc) s1_drop_push_child(ws[1], &next, small_wl, &sp, &use_heap);
            else if (g_s1_bigint_active != 0) s1_drop_push_bi(ws[1], &next, small_wl, &sp, &use_heap);
        } else if (kind == S1_KIND_BOX_BIG) {
            size_t nw = (size_t)s1_hdr_hi48(h);
            const int64_t *ws = (const int64_t *)p;
            const uint64_t *bm = (const uint64_t *)(ws + nw);
            for (size_t k = 0u; k < nw; ++k) {
                if (((bm[k >> 6] >> (k & 63u)) & 1u) != 0u) {
                    s1_drop_push_child(ws[k], &next, small_wl, &sp, &use_heap);
                } else if (g_s1_bigint_active != 0) {
                    s1_drop_push_bi(ws[k], &next, small_wl, &sp, &use_heap);
                }
            }
        }
        s1_rc_free_node(p);
    next_item:
        if (__builtin_expect(next != NULL, 1)) {
            p = next;
            continue;
        }
        if (sp == 0u) break;
        p = use_heap ? g_drop_stk[--sp] : small_wl[--sp];
    }
}

static void s1_rc_drop_zero_fast(void *root_p);

/* Dedicated frameless multi-RC-field S1_KIND_BOX dropper (g_s1_slow_flags == 0, rc == 1, k0 == S1_KIND_BOX, popcount(mask) >= 2).
 * Packs `a0` (low 16b) and `dead_k` (bits 16..23) into one register so the hot loop stays 100% frameless,
 * uses zero-reload RC check, and caches dead flat scalar array children directly into g_s1_farr_hot/slab. */
static S1_NOINLINE void s1_rc_drop_zero_box_multi(
    void *root_p,
    uint64_t meta0,
    uint64_t mask
) {
    const int64_t *ws = (const int64_t *)root_p;
    void *dead = NULL;
    uint64_t a0_dk = (meta0 >> 3) & 0xFFFu;
    do {
#if S1_X86_64_GNU_ASM
        uint64_t k;
        __asm__("bsf %1, %0" : "=r"(k) : "r"(mask));
#else
        uint64_t k = (uint64_t)__builtin_ctzll(mask);
#endif
        int64_t c = ws[k];
        if (__builtin_expect(c != 0, 1)) {
            void *cp = (void *)(uintptr_t)c;
            S1RcHdr *ch = s1_hdr(cp);
#if S1_X86_64_GNU_ASM
            __asm__ goto(
                "cmpq $1, %0\n\t"
                "je %l[bm_one]\n\t"
                "jl %l[next_bit]\n\t"
                "subq $1, %0"
                :
                : "m"(ch->rc)
                : "cc", "memory"
                : bm_one, next_bit
            );
            goto next_bit;
        bm_one:;
#else
            if (__builtin_expect((int64_t)ch->rc > 1, 1)) {
                ch->rc -= 1u;
                goto next_bit;
            }
            if (__builtin_expect(ch->rc != 1u, 0)) goto next_bit;
#endif
            {
                uint64_t cm = ch->meta;
                if (__builtin_expect(cm == (S1_KIND_ARR | S1_ARR_META_FLAT), 1)) {
                    if (s1_try_free_farr_nostrict((S1Arr *)cp, ch)) goto next_bit;
                } else {
                    uint64_t bd = cm - 21ULL;
                    if ((bd & ~0xF8ULL) == 0ULL
                        && s1_cache_push(s1_node_hot_slot_from_bd2(bd), s1_node_slab_from_bd2(bd), cp)) {
                        goto next_bit;
                    }
                }
                if (dead == NULL) {
                    dead = cp;
                    a0_dk |= (k << 16);
                } else {
                    uint32_t a0 = (uint32_t)(a0_dk & 0xFFFu);
                    uint32_t dk = (uint32_t)(a0_dk >> 16);
                    s1_hdr(root_p)->meta = s1_meta_pack(
                        S1_KIND_BOX, a0, (mask & (mask - 1u)) | (1ULL << dk) | (1ULL << k));
                    s1_rc_drop_iter(root_p);
                    return;
                }
            }
        }
    next_bit:
        mask &= mask - 1u;
    } while (mask != 0u);
    uint32_t a0 = (uint32_t)(a0_dk & 0xFFFu);
    S1RcHdr *h0 = s1_hdr(root_p);
    if (__builtin_expect(dead == NULL, 1)) {
        if (__builtin_expect((a0 - 2u) < (S1_NODE_SLAB_CLASSES - 2u), 1)
            && __builtin_expect(s1_cache_push(&g_s1_node_hot[a0], &g_s1_node_slab[a0], root_p), 1)) {
            return;
        }
        s1_rc_free_node_slow(root_p);
        return;
    }
    if (__builtin_expect((a0 - 2u) < (S1_NODE_SLAB_CLASSES - 2u), 1)
        && __builtin_expect(s1_cache_push(&g_s1_node_hot[a0], &g_s1_node_slab[a0], root_p), 1)) {
        s1_rc_drop_zero_fast(dead);
        return;
    }
    h0->meta = s1_meta_pack(S1_KIND_BOX, a0, 1ULL << (uint32_t)(a0_dk >> 16));
    s1_rc_drop_iter(root_p);
}

/* Precondition: g_s1_slow_flags == 0u; `p` is a dead wide inner node (`rc == 0` or `rc == 1`). */
S1_INLINE void s1_rc_free_winner_nostrict(void *p) {
    if (__builtin_expect(s1_slab_push(&g_s1_node_slab[S1_WINNER_N], p), 1)) return;
    if (__builtin_expect(g_s1_node_hot[S1_WINNER_N] == NULL, 1)) {
        S1RcHdr *h = s1_hdr(p);
        h->rc = 1u;
        h->meta = ((uint64_t)S1_WINNER_N << 3) + S1_KIND_BOX;
        g_s1_node_hot[S1_WINNER_N] = p;
        return;
    }
    s1_rc_free_node_slow(p);
}

/* Multi-branch wide scalar trie teardown fallback when >= 2 inner children die simultaneously. */
static S1_NOINLINE void s1_rc_drop_wtrie_multi(
    int64_t *first_dead,
    int64_t *cur,
    int start_i,
    uint32_t cur_rem
) {
    struct { int64_t *node; uint32_t rem; } stk[192];
    size_t sp = 0u;
    uint32_t ch_rem = cur_rem - 1u;
    stk[sp].node = first_dead; stk[sp].rem = ch_rem; sp++;
    stk[sp].node = (int64_t *)(uintptr_t)cur[start_i]; stk[sp].rem = ch_rem; sp++;
    for (int j = start_i + 1; j < (int)S1_WINNER_N; ++j) {
        int64_t cs = cur[j];
        if (cs == 0) break;
        int64_t *ch = (int64_t *)(uintptr_t)cs;
        S1RcHdr *chh = s1_hdr(ch);
        if (--chh->rc == 0u) {
            stk[sp].node = ch;
            stk[sp].rem = ch_rem;
            sp++;
        }
    }
    s1_rc_free_winner_nostrict(cur);
    while (sp > 0u) {
        --sp;
        int64_t *n = stk[sp].node;
        uint32_t r = stk[sp].rem;
        if (r == 1u) {
            for (int i = 0; i < (int)S1_WINNER_N; ++i) {
                int64_t cs = n[i];
                if (cs == 0) break;
                void *ch = (void *)(uintptr_t)cs;
                S1RcHdr *chh = s1_hdr(ch);
                if (__builtin_expect(--chh->rc == 0u, 0)) {
                    s1_wleaf_free_nostrict(ch, chh);
                }
            }
        } else {
            uint32_t nr = r - 1u;
            for (int i = 0; i < (int)S1_WINNER_N; ++i) {
                int64_t cs = n[i];
                if (cs == 0) break;
                int64_t *ch = (int64_t *)(uintptr_t)cs;
                S1RcHdr *chh = s1_hdr(ch);
                if (__builtin_expect(--chh->rc == 0u, 0)) {
                    if (__builtin_expect(sp < 192u, 1)) {
                        stk[sp].node = ch;
                        stk[sp].rem = nr;
                        sp++;
                    } else {
                        s1_rc_drop_iter(ch);
                    }
                }
            }
        }
        s1_rc_free_winner_nostrict(n);
    }
}

/* Inlineable depth-aware fast dropper for a wide scalar trie root (`g_s1_slow_flags == 0u`). */
S1_INLINE void s1_rc_drop_wtrie_root_inline(void *root, uint64_t meta0) {
    if (__builtin_expect(root == NULL, 0)) return;
    S1RcHdr *rh = s1_hdr(root);
    if (__builtin_expect(--rh->rc != 0u, 0)) return;
    int64_t *cur = (int64_t *)root;
    if (__builtin_expect((uint16_t)meta0 != (uint16_t)(S1_KIND_ARR | S1_ARR_META_WIDE_TRIE | (1ULL << 4)), 1)) {
        uint32_t rem = (uint32_t)((meta0 >> 4) & 31u);
        if (__builtin_expect(rem == 0u, 0)) {
            s1_wleaf_free_nostrict(root, rh);
            return;
        }
        while (rem > 1u) {
            int64_t *dead_inner = NULL;
            int64_t wlast = cur[S1_WINNER_N - 1u];
#define S1_WTRIE_DEC_INN(IDX, PTR) do { \
    int64_t *_ch = (int64_t *)(uintptr_t)(PTR); \
    S1RcHdr *_chh = s1_hdr(_ch); \
    if (__builtin_expect(--_chh->rc == 0u, 0)) { \
        if (__builtin_expect(dead_inner == NULL, 1)) { \
            dead_inner = _ch; \
        } else { \
            s1_rc_drop_wtrie_multi(dead_inner, cur, (IDX), rem); \
            return; \
        } \
    } \
} while (0)
            if (__builtin_expect(wlast != 0, 1)) {
#if S1_WINNER_N == 8u
                int64_t w0 = cur[0], w1 = cur[1], w2 = cur[2], w3 = cur[3];
                int64_t w4 = cur[4], w5 = cur[5], w6 = cur[6];
                S1_WTRIE_DEC_INN(0, w0);
                S1_WTRIE_DEC_INN(1, w1);
                S1_WTRIE_DEC_INN(2, w2);
                S1_WTRIE_DEC_INN(3, w3);
                S1_WTRIE_DEC_INN(4, w4);
                S1_WTRIE_DEC_INN(5, w5);
                S1_WTRIE_DEC_INN(6, w6);
                S1_WTRIE_DEC_INN(7, wlast);
#elif S1_WINNER_N == 4u
                int64_t w0 = cur[0], w1 = cur[1], w2 = cur[2];
                S1_WTRIE_DEC_INN(0, w0);
                S1_WTRIE_DEC_INN(1, w1);
                S1_WTRIE_DEC_INN(2, w2);
                S1_WTRIE_DEC_INN(3, wlast);
#else
                for (int i = 0; i < (int)S1_WINNER_N; ++i) S1_WTRIE_DEC_INN(i, cur[i]);
#endif
            } else {
                for (int i = 0; i < (int)S1_WINNER_N - 1; ++i) {
                    int64_t cs = cur[i];
                    if (cs == 0) break;
                    S1_WTRIE_DEC_INN(i, cs);
                }
            }
#undef S1_WTRIE_DEC_INN
            s1_rc_free_winner_nostrict(cur);
            if (dead_inner == NULL) return;
            cur = dead_inner;
            rem -= 1u;
        }
    }
    /* Bottom inner level (rem == 1u): every child is a wide leaf (zero meta load, zero multi fallback). */
    int64_t wlast = cur[S1_WINNER_N - 1u];
#define S1_WTRIE_DEC_LEAF(PTR) do { \
    void *_lf = (void *)(uintptr_t)(PTR); \
    S1RcHdr *_lfh = s1_hdr(_lf); \
    if (__builtin_expect(--_lfh->rc == 0u, 0)) { \
        s1_wleaf_free_nostrict(_lf, _lfh); \
    } \
} while (0)
    if (__builtin_expect(wlast != 0, 1)) {
#if S1_WINNER_N == 8u
        int64_t w0 = cur[0], w1 = cur[1], w2 = cur[2], w3 = cur[3];
        int64_t w4 = cur[4], w5 = cur[5], w6 = cur[6];
        S1_WTRIE_DEC_LEAF(w0);
        S1_WTRIE_DEC_LEAF(w1);
        S1_WTRIE_DEC_LEAF(w2);
        S1_WTRIE_DEC_LEAF(w3);
        S1_WTRIE_DEC_LEAF(w4);
        S1_WTRIE_DEC_LEAF(w5);
        S1_WTRIE_DEC_LEAF(w6);
        S1_WTRIE_DEC_LEAF(wlast);
#elif S1_WINNER_N == 4u
        int64_t w0 = cur[0], w1 = cur[1], w2 = cur[2];
        S1_WTRIE_DEC_LEAF(w0);
        S1_WTRIE_DEC_LEAF(w1);
        S1_WTRIE_DEC_LEAF(w2);
        S1_WTRIE_DEC_LEAF(wlast);
#else
        for (int i = 0; i < (int)S1_WINNER_N; ++i) S1_WTRIE_DEC_LEAF(cur[i]);
#endif
    } else {
        for (int i = 0; i < (int)S1_WINNER_N - 1; ++i) {
            int64_t cs = cur[i];
            if (cs == 0) break;
            S1_WTRIE_DEC_LEAF(cs);
        }
    }
#undef S1_WTRIE_DEC_LEAF
    s1_rc_free_winner_nostrict(cur);
}

static S1_NOINLINE void s1_rc_drop_wtrie_root_nostrict(void *root, uint64_t meta0) {
    s1_rc_drop_wtrie_root_inline(root, meta0);
}

/* Depth-aware fast dropper for dead (`rc == 1`) tail-free wide scalar tries (`g_s1_slow_flags == 0u`).
 * Zero tail checks, zero child `meta & 7` loads, and direct inline leaf freeing at bottom level. */
static S1_NOINLINE void s1_rc_drop_wtrie(S1Arr *ar, S1RcHdr *h0, uint64_t meta0) {
    void *root = (void *)(ar->u.t.rs);
    s1_rc_free_node_cls_nostrict(ar, h0, 3u);
    s1_rc_drop_wtrie_root_inline(root, meta0);
}

/* Precondition: g_s1_slow_flags == 0u; `p` is a dead S1ArrNode (`rc == 0` or `rc == 1`). */
S1_INLINE void s1_rc_free_arrnode9_nostrict(S1ArrNode *p) {
    if (__builtin_expect(g_s1_node_hot[9u] == NULL, 0)) {
        S1RcHdr *h = s1_hdr(p);
        h->rc = 1u;
        h->meta = (9ULL << 3) + S1_KIND_BOX;
        g_s1_node_hot[9u] = (void *)p;
        return;
    }
    if (__builtin_expect(s1_slab_push(&g_s1_node_slab[9u], (void *)p), 1)) return;
    s1_rc_free_node_slow((void *)p);
}

/* Multi-branch scalar trie teardown fallback when >= 2 inner children die simultaneously.
 * Precondition: g_s1_slow_flags == 0u; slots[0..start_i] of `cur` already decremented with `first_dead`
 * (rc == 0) as the first dead inner child and slots[start_i] (rc == 0) as the 2nd dead inner child. */
static S1_NOINLINE void s1_rc_drop_trie_scalar_multi(
    S1ArrNode *first_dead,
    S1ArrNode *cur,
    int start_i
) {
    S1ArrNode *stk[192];
    size_t sp = 0u;
    stk[sp++] = first_dead;
    stk[sp++] = (S1ArrNode *)(uintptr_t)cur->slots[start_i];
    for (int j = start_i + 1; j < 8; ++j) {
        int64_t cs = cur->slots[j];
        if (cs == 0) break;
        S1ArrNode *ch = (S1ArrNode *)(uintptr_t)cs;
        S1RcHdr *chh = s1_hdr(ch);
        if (--chh->rc == 0u) {
            if ((chh->meta & 7u) == S1_KIND_ARR_LEAF) {
                s1_rc_free_arrnode9_nostrict(ch);
            } else {
                stk[sp++] = ch;
            }
        }
    }
    s1_rc_free_arrnode9_nostrict(cur);
    while (sp > 0u) {
        S1ArrNode *n = stk[--sp];
        for (int i = 0; i < 8; ++i) {
            int64_t cs = n->slots[i];
            if (cs == 0) break;
            S1ArrNode *ch = (S1ArrNode *)(uintptr_t)cs;
            S1RcHdr *chh = s1_hdr(ch);
            if (__builtin_expect(--chh->rc == 0u, 0)) {
                if ((chh->meta & 7u) == S1_KIND_ARR_LEAF) {
                    s1_rc_free_arrnode9_nostrict(ch);
                } else if (__builtin_expect(sp < 192u, 1)) {
                    stk[sp++] = ch;
                } else {
                    s1_rc_drop_iter(ch);
                }
            }
        }
        s1_rc_free_arrnode9_nostrict(n);
    }
}

/* Frameless fast dropper for dead (`rc == 1`) non-flat scalar 8-way vector tries (`g_s1_slow_flags == 0u`).
 * Unrolls full 8-child inner nodes (no null checks, no loop counter, 2-insn `--rc == 0` per slot). */
static S1_NOINLINE void s1_rc_drop_trie_scalar(S1Arr *ar, S1RcHdr *h0) {
    S1ArrNode *root = (S1ArrNode *)(ar->u.t.rs);
    S1ArrNode *tail = ar->u.t.tail;
    s1_rc_free_node_cls_nostrict(ar, h0, 3u);
    if (__builtin_expect(tail != NULL, 1)) {
        S1RcHdr *th = s1_hdr(tail);
        if (__builtin_expect(--th->rc == 0u, 0)) {
            s1_rc_free_arrnode9_nostrict(tail);
        }
    }
    if (__builtin_expect(root == NULL, 0)) return;
    S1RcHdr *rh = s1_hdr(root);
    if (__builtin_expect(--rh->rc != 0u, 0)) return;
    if (__builtin_expect((rh->meta & 7u) == S1_KIND_ARR_LEAF, 0)) {
        s1_rc_free_arrnode9_nostrict(root);
        return;
    }
    S1ArrNode *cur = root;
    for (;;) {
        S1ArrNode *dead_inner = NULL;
        int64_t w7 = cur->slots[7];
#define S1_TRIE_DEC_SLOT(IDX, PTR) do { \
    S1ArrNode *_ch = (S1ArrNode *)(uintptr_t)(PTR); \
    S1RcHdr *_chh = s1_hdr(_ch); \
    if (__builtin_expect(--_chh->rc == 0u, 0)) { \
        if ((_chh->meta & 7u) == S1_KIND_ARR_LEAF) { \
            s1_rc_free_arrnode9_nostrict(_ch); \
        } else if (__builtin_expect(dead_inner == NULL, 1)) { \
            dead_inner = _ch; \
        } else { \
            s1_rc_drop_trie_scalar_multi(dead_inner, cur, (IDX)); \
            return; \
        } \
    } \
} while (0)
        if (__builtin_expect(w7 != 0, 1)) {
            int64_t w0 = cur->slots[0], w1 = cur->slots[1], w2 = cur->slots[2], w3 = cur->slots[3];
            int64_t w4 = cur->slots[4], w5 = cur->slots[5], w6 = cur->slots[6];
            S1_TRIE_DEC_SLOT(0, w0);
            S1_TRIE_DEC_SLOT(1, w1);
            S1_TRIE_DEC_SLOT(2, w2);
            S1_TRIE_DEC_SLOT(3, w3);
            S1_TRIE_DEC_SLOT(4, w4);
            S1_TRIE_DEC_SLOT(5, w5);
            S1_TRIE_DEC_SLOT(6, w6);
            S1_TRIE_DEC_SLOT(7, w7);
        } else {
            for (int i = 0; i < 7; ++i) {
                int64_t cs = cur->slots[i];
                if (cs == 0) break;
                S1_TRIE_DEC_SLOT(i, cs);
            }
        }
#undef S1_TRIE_DEC_SLOT
        s1_rc_free_arrnode9_nostrict(cur);
        if (dead_inner == NULL) return;
        cur = dead_inner;
    }
}

/* Non-box multi-child fast drop (RC-bearing flat arrays, RC pairs, inline non-RC arrays, non-RC leaves). */
static S1_NOINLINE void s1_rc_drop_zero_other(void *root_p, uint64_t meta0) {
    S1RcHdr *h0 = s1_hdr(root_p);
    uint32_t k0 = (uint32_t)(meta0 & 7u);
    uint32_t a0 = (uint32_t)((meta0 >> 3) & 0xFFFu);
    if (k0 == S1_KIND_ARR) {
        S1Arr *ar = (S1Arr *)root_p;
        if ((a0 & S1_ARR_AUX_PACKED_F32) != 0u) {
            float *fdata = (float *)(void *)ar->u.f.data;
            if (fdata != NULL) {
                free(fdata);
                ar->u.f.data = NULL;
                ar->u.f.cap = 0;
            }
            s1_rc_free_node_cls_nostrict(root_p, h0, (uint32_t)(sizeof(S1Arr) / 8u));
            return;
        }
        if ((a0 & (S1_ARR_AUX_FLAT | 1u)) == S1_ARR_AUX_FLAT) {
            if (s1_try_free_farr_any(ar, h0)) return;
            int64_t *data = ar->u.f.data;
            if (data != NULL) {
                s1_flat_buf_free(data, ar->u.f.cap);
                ar->u.f.data = NULL;
                ar->u.f.cap = 0;
            }
            s1_rc_free_node_cls_nostrict(root_p, h0, (uint32_t)(sizeof(S1Arr) / 8u));
            return;
        }
        if ((a0 & (S1_ARR_AUX_FLAT | 1u)) == (S1_ARR_AUX_FLAT | 1u)) {
            int64_t *data = ar->u.f.data;
            if (data != NULL) {
                int64_t len = ar->len;
                void *dead = NULL;
                int64_t dead_i = -1;
                for (int64_t i = 0; i < len; ++i) {
                    int64_t c = data[i];
                    if (c == 0) continue;
                    void *cp = (void *)(uintptr_t)c;
                    S1RcHdr *ch = s1_hdr(cp);
                    if (__builtin_expect((int64_t)ch->rc > 1, 1)) {
                        ch->rc -= 1u;
                    } else if (__builtin_expect(ch->rc == 1u, 1)) {
                        if (s1_try_free_leaf_nostrict(cp, ch)) continue;
                        if (dead == NULL) {
                            dead = cp;
                            dead_i = i;
                        } else {
                            for (int64_t j = 0; j < i; ++j) data[j] = 0;
                            data[dead_i] = (int64_t)(uintptr_t)dead;
                            s1_rc_drop_iter(root_p);
                            return;
                        }
                    } else if (__builtin_expect(ch->rc != S1_RC_IMMORTAL, 0)) {
                        ch->rc -= 1u;
                    }
                }
                int64_t cap = ar->u.f.cap;
                if (dead == NULL) {
                    if (__builtin_expect(s1_buf_slab_cap_ok(cap), 1)) {
                        uint64_t bi = s1_buf_slab_bi_unchecked(cap);
                        if (__builtin_expect(s1_cache_push(&g_s1_farr_hot[bi], &g_s1_farr_slab[bi], root_p), 1)) {
                            h0->meta = (uint64_t)S1_KIND_ARR | S1_ARR_META_FLAT;
                            return;
                        }
                    }
                    ar->len = 0;
                    s1_rc_drop_iter(root_p);
                    return;
                }
                if (__builtin_expect(s1_buf_slab_cap_ok(cap), 1)) {
                    uint64_t bi = s1_buf_slab_bi_unchecked(cap);
                    if (__builtin_expect(s1_cache_push(&g_s1_farr_hot[bi], &g_s1_farr_slab[bi], root_p), 1)) {
                        h0->meta = (uint64_t)S1_KIND_ARR | S1_ARR_META_FLAT;
                        s1_rc_drop_zero_fast(dead);
                        return;
                    }
                }
                for (int64_t j = 0; j < len; ++j) data[j] = 0;
                data[dead_i] = (int64_t)(uintptr_t)dead;
                s1_rc_drop_iter(root_p);
                return;
            }
            s1_rc_free_node_cls_nostrict(root_p, h0, (uint32_t)(sizeof(S1Arr) / 8u));
            return;
        }
        if ((a0 & (S1_ARR_AUX_FLAT | S1_ARR_AUX_WIDE_TRIE | S1_ARR_AUX_PACKED_F32 | 1u)) == 0u && ar->len <= 2) {
            s1_rc_free_node_cls_nostrict(root_p, h0, (uint32_t)(sizeof(S1Arr) / 8u));
            return;
        }
    }
    if (k0 == S1_KIND_PAIR) {
        const int64_t *ws = (const int64_t *)root_p;
        int w0_rc = (a0 == S1_PAIR_W0_RC || a0 == S1_PAIR_BOTH_RC);
        int w1_rc = s1_pair_w1_is_rc(h0, ws);
        void *dead = NULL;
        int dead_is_w0 = 0;
        if (w0_rc && ws[0] != 0) {
            void *cp = (void *)(uintptr_t)ws[0];
            S1RcHdr *ch = s1_hdr(cp);
            uint64_t crc = ch->rc;
            if (crc == 1u) {
                if (!s1_try_free_leaf_nostrict(cp, ch)) {
                    dead = cp;
                    dead_is_w0 = 1;
                }
            } else if (crc != S1_RC_IMMORTAL) {
                ch->rc = crc - 1u;
            }
        }
        if (w1_rc && ws[1] != 0) {
            void *cp = (void *)(uintptr_t)ws[1];
            S1RcHdr *ch = s1_hdr(cp);
            uint64_t crc = ch->rc;
            if (crc == 1u) {
                if (!s1_try_free_leaf_nostrict(cp, ch)) {
                    if (dead == NULL) {
                        dead = cp;
                        dead_is_w0 = 0;
                    } else {
                        s1_rc_drop_iter(root_p);
                        return;
                    }
                }
            } else if (crc != S1_RC_IMMORTAL) {
                ch->rc = crc - 1u;
            }
        }
        if (__builtin_expect(dead == NULL, 1)) {
            s1_rc_free_node_cls_nostrict(root_p, h0, 2u);
            return;
        }
        if (__builtin_expect(s1_node_cache_push_norm(2u, root_p, 0), 1)) {
            s1_rc_drop_zero_fast(dead);
            return;
        }
        h0->meta = s1_meta_pack(S1_KIND_PAIR, dead_is_w0 ? S1_PAIR_W0_RC : S1_PAIR_W1_RC, 0u);
        s1_rc_drop_iter(root_p);
        return;
    }
    if (k0 == S1_KIND_ARR_LEAF && (a0 & 1u) == 0u) {
        if ((a0 & S1_ARR_AUX_WIDE_TRIE) != 0u) {
            s1_wleaf_free_nostrict(root_p, h0);
            return;
        }
        s1_rc_free_node_cls_nostrict(root_p, h0, (uint32_t)(sizeof(S1ArrNode) / 8u));
        return;
    }
    if (k0 == S1_KIND_MAP_NODE && (a0 & 3u) == 0u) {
        const S1MapNode *m = (const S1MapNode *)root_p;
        if (m->left == NULL && m->right == NULL) {
            s1_rc_free_node_cls_nostrict(root_p, h0, 5u);
            return;
        }
    }
    s1_rc_drop_iter(root_p);
}

/* Frameless non-scalar-box Perceus drop dispatcher (g_s1_slow_flags == 0, rc == 1).
 * Entered directly from s1_rc_drop with preloaded `meta0` (skipping redundant meta reload & scalar-box check);
 * tail-loops on single-RC-field boxes in O(1) C stack with zero callee-saved spills. */
static S1_NOINLINE void s1_rc_drop_zero_nonscalar(void *root_p, uint64_t meta0) {
    for (;;) {
        S1RcHdr *h0 = s1_hdr(root_p);
        uint32_t k0 = (uint32_t)(meta0 & 7u);
        if (__builtin_expect(k0 == S1_KIND_BOX, 1)) {
            uint64_t mask = meta0 >> 16;
            if (__builtin_expect((mask & (mask - 1u)) != 0u, 1)) {
                s1_rc_drop_zero_box_multi(root_p, meta0, mask);
                return;
            }
            if (__builtin_expect(mask != 0u, 1)) {
                uint32_t a0 = (uint32_t)((meta0 >> 3) & 0xFFFu);
#if S1_X86_64_GNU_ASM
                uint64_t fidx;
                __asm__("bsf %1, %0" : "=r"(fidx) : "r"(mask));
#else
                uint64_t fidx = (uint64_t)__builtin_ctzll(mask);
#endif
                int64_t c = ((const int64_t *)root_p)[fidx];
                if (__builtin_expect(c != 0, 1)) {
                    void *cp = (void *)(uintptr_t)c;
                    S1RcHdr *ch = s1_hdr(cp);
#if S1_X86_64_GNU_ASM
                    __asm__ goto(
                        "cmpq $1, %0\n\t"
                        "je %l[b1_one]\n\t"
                        "jl %l[b1_free_root]\n\t"
                        "subq $1, %0"
                        :
                        : "m"(ch->rc)
                        : "cc", "memory"
                        : b1_one, b1_free_root
                    );
                    goto b1_free_root;
                b1_one:;
#else
                    if (__builtin_expect((int64_t)ch->rc > 1, 1)) {
                        ch->rc -= 1u;
                        goto b1_free_root;
                    }
                    if (__builtin_expect(ch->rc != 1u, 0)) goto b1_free_root;
#endif
                    if (__builtin_expect((a0 - 2u) < (S1_NODE_SLAB_CLASSES - 2u), 1)) {
                        if (__builtin_expect(s1_cache_push(&g_s1_node_hot[a0], &g_s1_node_slab[a0], root_p), 1)) {
                            root_p = cp;
                            meta0 = ch->meta;
                            goto check_scalar;
                        }
                    } else if (a0 == 1u) {
                        if (__builtin_expect(s1_slab_push(&g_s1_node_slab[1u], root_p), 1)) {
                            root_p = cp;
                            meta0 = ch->meta;
                            goto check_scalar;
                        }
                    }
                    s1_rc_drop_iter(root_p);
                    return;
                }
            b1_free_root:
                s1_rc_free_box_cls_nostrict(root_p, h0, a0);
                return;
            }
            uint32_t a0 = (uint32_t)((meta0 >> 3) & 0xFFFu);
            if (a0 == 1u) {
                s1_rc_free_node_cls_nostrict(root_p, h0, 1u);
                return;
            }
            s1_rc_free_node_slow(root_p);
            return;
        }
        if (__builtin_expect(meta0 == (S1_KIND_ARR | S1_ARR_META_FLAT), 1)) {
            if (__builtin_expect(s1_try_free_farr_nostrict((S1Arr *)root_p, h0), 1)) return;
            s1_rc_drop_iter(root_p);
            return;
        }
        if ((meta0 & 0xFFFFULL) == S1_KIND_PAIR) {
            s1_rc_free_node_cls_nostrict(root_p, h0, 2u);
            return;
        }
        uint32_t a0 = (uint32_t)((meta0 >> 3) & 0xFFFu);
        if (k0 == S1_KIND_STR && (a0 == 0u || a0 == S1_AUX_ISET)) {
            s1_rc_free_node_cls_nostrict(root_p, h0, a0 == 0u ? (uint32_t)(meta0 >> 16) : 0u);
            return;
        }
        if (k0 == S1_KIND_ARR) {
            if ((a0 & S1_ARR_AUX_WIDE_TRIE) != 0u) {
                s1_rc_drop_wtrie((S1Arr *)root_p, h0, meta0);
                return;
            }
            if ((a0 & (S1_ARR_AUX_FLAT | S1_ARR_AUX_PACKED_F32 | 1u)) == 0u && ((const S1Arr *)root_p)->len > 2) {
                s1_rc_drop_trie_scalar((S1Arr *)root_p, h0);
                return;
            }
        }
        s1_rc_drop_zero_other(root_p, meta0);
        return;
    check_scalar:;
        uint64_t bd = meta0 - 21ULL;
        if (__builtin_expect((bd & ~0xF8ULL) == 0ULL, 1)) {
            if (__builtin_expect(
                    s1_cache_push(s1_node_hot_slot_from_bd2(bd), s1_node_slab_from_bd2(bd), root_p),
                    1)) {
                return;
            }
            s1_rc_free_node_slow(root_p);
            return;
        }
    }
}

static S1_NOINLINE void s1_rc_drop_zero_fast(void *root_p) {
    uint64_t meta0 = s1_hdr(root_p)->meta;
    uint64_t bd = meta0 - 21ULL;
    if (__builtin_expect((bd & ~0xF8ULL) == 0ULL, 1)) {
        if (__builtin_expect(
                s1_cache_push(s1_node_hot_slot_from_bd2(bd), s1_node_slab_from_bd2(bd), root_p),
                1)) {
            return;
        }
        s1_rc_free_node_slow(root_p);
        return;
    }
    s1_rc_drop_zero_nonscalar(root_p, meta0);
}

static S1_NOINLINE void s1_rc_drop_slow_mode(int64_t p_i64) {
    if (p_i64 == 0) return;
    if (s1_rt_strict_on()) s1_strict_audit_ptr(p_i64, "s1_rc_drop");
    void *p = (void *)(uintptr_t)p_i64;
    S1RcHdr *h = s1_hdr(p);
    if (h->rc == S1_RC_IMMORTAL) return;
    if (--h->rc == 0u) s1_rc_drop_iter(p);
}

void s1_rc_drop(int64_t p_i64) {
    if (__builtin_expect(p_i64 <= g_s1_fast_ptr_floor, 0)) { s1_rc_drop_slow_mode(p_i64); return; }
    void *p = (void *)(uintptr_t)p_i64;
    S1RcHdr *h = s1_hdr(p);
#if S1_X86_64_GNU_ASM
    __asm__ goto(
        "cmpq $1, -16(%0)\n\t"
        "jne %l[drop_not_one]"
        :
        : "r"(p)
        : "cc"
        : drop_not_one
    );
#else
    if (__builtin_expect(h->rc != 1u, 0)) goto drop_not_one;
#endif
    {
        uint64_t meta = h->meta;
        uint64_t bd = meta - 21ULL;
        if (__builtin_expect((bd & ~0xF8ULL) == 0ULL, 1)) {
            if (__builtin_expect(
                    s1_cache_push(s1_node_hot_slot_from_bd2(bd), s1_node_slab_from_bd2(bd), p),
                    1)) {
                return;
            }
            s1_rc_free_node_slow(p);
            return;
        }
        s1_rc_drop_zero_nonscalar(p, meta);
        return;
    }
drop_not_one:
#if S1_X86_64_GNU_ASM
    __asm__ goto(
        "cmpq $-1, -16(%0)\n\t"
        "je %l[drop_imm]\n\t"
        "subq $1, -16(%0)"
        :
        : "r"(p)
        : "cc", "memory"
        : drop_imm
    );
drop_imm:;
#else
    if (__builtin_expect(h->rc != S1_RC_IMMORTAL, 1)) h->rc -= 1u;
#endif
}

static S1_NOINLINE void s1_tagged_bad_mode_slow(int64_t mode_enc) {
    if (s1_rt_strict_on()) {
        s1_strict_trap("s1_tagged_is_rc", "corrupt tagged RC mode", 0u, (uint64_t)mode_enc);
    }
}

static inline int s1_tagged_is_rc(int64_t tag, int64_t mode_enc) {
    if (__builtin_expect(mode_enc == 0, 1)) return tag == 0;
    if (mode_enc == 1) return tag != 0;
    if (__builtin_expect(mode_enc >= 2, 1)) return tag == (mode_enc >> 2);
    s1_tagged_bad_mode_slow(mode_enc);
    return 0;
}

void s1_rc_dup_tagged(int64_t tag, int64_t pay, int64_t mode_enc) {
    if (s1_tagged_is_rc(tag, mode_enc)) {
        if (__builtin_expect(pay != 0, 1)) s1_rc_dup(pay);
    } else if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
        s1_int_dup(pay);
    }
}

void s1_rc_drop_tagged(int64_t tag, int64_t pay, int64_t mode_enc) {
    if (s1_tagged_is_rc(tag, mode_enc)) {
        if (__builtin_expect(pay != 0, 1)) s1_rc_drop(pay);
    } else if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
        s1_int_drop(pay);
    }
}

void s1_rc_dup_taglist(int64_t tag, int64_t pay, int64_t list_ptr, int64_t is_neg) {
    if (__builtin_expect(pay == 0, 0)) return;
    int hit = s1_tag_in_list(tag, (uint64_t)(uintptr_t)list_ptr);
    if (is_neg ? !hit : hit) s1_rc_dup(pay);
    else if (__builtin_expect(g_s1_bigint_active != 0, 0)) s1_int_dup(pay);
}

void s1_rc_drop_taglist(int64_t tag, int64_t pay, int64_t list_ptr, int64_t is_neg) {
    if (__builtin_expect(pay == 0, 0)) return;
    int hit = s1_tag_in_list(tag, (uint64_t)(uintptr_t)list_ptr);
    if (is_neg ? !hit : hit) s1_rc_drop(pay);
    else if (__builtin_expect(g_s1_bigint_active != 0, 0)) s1_int_drop(pay);
}

/* --- Box & Pair Allocation + `rc == 1` In-Place Reuse --- */
int64_t s1_box_alloc_big(int64_t nwords, int64_t rodata_bm_ptr);

static S1_NOINLINE int64_t s1_box_alloc_slow(int64_t nwords, int64_t ptr_mask48) {
    if (nwords <= 0) nwords = 1;
    if (nwords == 1) {
        void *p = s1_slab_pop(&g_s1_node_slab[1u]);
        if (p != NULL) {
            s1_hdr(p)->meta = ((uint64_t)ptr_mask48 << 16) + 8ULL + S1_KIND_BOX;
            *(int64_t *)p = 0;
            return (int64_t)(uintptr_t)p;
        }
    } else if (nwords == 33) {
        void *p = s1_cache_pop(&g_s1_node_hot[33u], &g_s1_node_slab[33u]);
        if (p != NULL) {
            s1_hdr(p)->meta = ((uint64_t)ptr_mask48 << 16) + (33ULL << 3) + S1_KIND_BOX;
            return (int64_t)(uintptr_t)p;
        }
    }
    if (nwords > 4095) return s1_box_alloc_big(nwords, 0);
    if ((uint64_t)nwords > SIZE_MAX / 8u) s1_oom_abort("s1_box_alloc_slow");
    size_t nb = (size_t)nwords * 8u;
    uint64_t meta = s1_meta_pack(S1_KIND_BOX, (uint32_t)nwords, (uint64_t)ptr_mask48);
    void *p = s1_rc_alloc_raw_slow(nb, meta);
    memset(p, 0, nb);
    return (int64_t)(uintptr_t)p;
}

/* Allocates an `nwords`-word Perceus box.
 * All compiler-emitted `nwords >= 2` sites (`emit_alloc_words_rc`) immediately initialize every slot `0..nwords-1`
 * in the same basic block, so slab-reused `2..33`-word boxes skip redundant payload zeroing (strict/slow paths
 * still zero via memset, and `s1_box_alloc_zeroed` / `zed_s1_alloc` zero for internal/legacy callers).
 * `g_s1_node_hot[0]` and `g_s1_node_hot[1]` remain NULL forever, enabling a single unsigned bound check.
 * Invariant: every non-NULL node in `g_s1_node_hot[2..32]` already has `rc == 1`, low-16 meta == `(cls<<3)|5`,
 * and top-16 meta == 0; since `nwords <= 32` only uses mask bits 0..31, writing a 32-bit mask at `p - 6`
 * updates `h->meta` in a single `movl` instruction on little-endian targets! */
int64_t s1_box_alloc(int64_t nwords, int64_t ptr_mask48) {
    uint64_t cls = (uint64_t)nwords;
    if (__builtin_expect(cls <= 32u, 1)) {
        void *p = g_s1_node_hot[cls];
        if (__builtin_expect(p != NULL, 1)) {
            g_s1_node_hot[cls] = NULL;
#if S1_LITTLE_ENDIAN
            uint32_t m32 = (uint32_t)ptr_mask48;
            memcpy((char *)p - 6, &m32, 4u);
#else
            s1_hdr(p)->meta = ((uint64_t)ptr_mask48 << 16) + (cls << 3) + S1_KIND_BOX;
#endif
            return (int64_t)(uintptr_t)p;
        }
        if (__builtin_expect(cls >= 2u, 1)) {
            p = s1_slab_pop(&g_s1_node_slab[cls]);
            if (__builtin_expect(p != NULL, 1)) {
                s1_hdr(p)->meta = ((uint64_t)ptr_mask48 << 16) + (cls << 3) + S1_KIND_BOX;
                return (int64_t)(uintptr_t)p;
            }
        }
    }
    return s1_box_alloc_slow(nwords, ptr_mask48);
}

static int64_t s1_box_alloc_zeroed(int64_t nwords, int64_t ptr_mask48) {
    int64_t nw = nwords > 0 ? nwords : 1;
    int64_t p = s1_box_alloc(nw, ptr_mask48);
    if (nw <= 4095) memset((void *)(uintptr_t)p, 0, (size_t)nw * 8u);
    return p;
}

int64_t s1_box_alloc_big(int64_t nwords, int64_t rodata_bm_ptr) {
    if (nwords <= 0) nwords = 1;
    if ((uint64_t)nwords > 0x0000FFFFFFFFFFFFULL || (uint64_t)nwords > SIZE_MAX / 16u) s1_oom_abort("s1_box_alloc_big");
    size_t nw = (size_t)nwords;
    size_t bm_words = (nw + 63u) / 64u;
    size_t total = (nw + bm_words) * 8u;
    uint64_t meta = s1_meta_pack(S1_KIND_BOX_BIG, 0u, (uint64_t)nw);
    int64_t *p = (int64_t *)s1_rc_alloc_raw(total, meta);
    memset(p, 0, nw * 8u);
    if (rodata_bm_ptr != 0) {
        memcpy(p + nw, (const void *)(uintptr_t)rodata_bm_ptr, bm_words * 8u);
    } else {
        memset(p + nw, 0, bm_words * 8u);
    }
    return (int64_t)(uintptr_t)p;
}

int64_t zed_s1_alloc(int64_t nwords) { return s1_box_alloc_zeroed(nwords, 0); }

S1Word s1_box_get_rc_word(int64_t p_i64, int64_t idx) {
    if (s1_rt_strict_on() && p_i64 != 0) s1_strict_audit_ptr(p_i64, "s1_box_get_rc_word");
    if (p_i64 == 0 || idx < 0 || !s1_is_heap_ptr(p_i64)) {
        S1Word w = {1, 0};
        return w;
    }
    const void *p = (const void *)(uintptr_t)p_i64;
    const S1RcHdr *h = s1_chdr(p);
    uint32_t kind = s1_hdr_kind(h);
    const int64_t *ws = (const int64_t *)p;
    int is_rc = 0;
    if (kind == S1_KIND_BOX) {
        if ((uint64_t)idx >= (uint64_t)s1_hdr_aux(h)) { S1Word w = {1, 0}; return w; }
        if ((uint64_t)idx < 48u) is_rc = (int)((s1_hdr_hi48(h) >> (uint32_t)idx) & 1u);
    } else if (kind == S1_KIND_BOX_BIG) {
        size_t nw = (size_t)s1_hdr_hi48(h);
        if ((size_t)idx >= nw) { S1Word w = {1, 0}; return w; }
        const uint64_t *bm = (const uint64_t *)(ws + nw);
        is_rc = (int)((bm[(size_t)idx >> 6] >> ((size_t)idx & 63u)) & 1u);
    } else if (kind == S1_KIND_PAIR) {
        if (idx >= 2) { S1Word w = {1, 0}; return w; }
        is_rc = (idx == 0) ? (s1_hdr_aux(h) == S1_PAIR_W0_RC || s1_hdr_aux(h) == S1_PAIR_BOTH_RC)
                           : s1_pair_w1_is_rc(h, ws);
    } else {
        if (s1_rt_strict_on()) {
            s1_strict_trap("s1_box_get_rc_word", "unexpected non-box kind", (uintptr_t)p_i64, (uint64_t)kind);
        }
        S1Word w = {1, 0};
        return w;
    }
    int64_t val = ws[idx];
    s1_dup_elem(val, (uint32_t)is_rc);
    S1Word w = {is_rc ? 0 : 1, val};
    return w;
}

int64_t s1_heap_alloc(int64_t nbytes) {
    if (nbytes <= 0) nbytes = 8;
    size_t nb = ((size_t)nbytes + 7u) & ~(size_t)7u;
    uint32_t cls = s1_str_slab_cls(nb);
    void *p = cls != 0u
        ? s1_slab_alloc_cls(cls, s1_meta_pack(S1_KIND_STR, 0u, (uint64_t)cls))
        : s1_rc_alloc_raw_slow(nb, s1_meta_pack(S1_KIND_STR, 0u, 0u));
    memset(p, 0, nb);
    return (int64_t)(uintptr_t)p;
}

int64_t s1_box_take_field(int64_t box_ptr, int64_t fpos) {
    if (box_ptr == 0 || fpos < 0) return 0;
    if (s1_rt_strict_on()) s1_strict_audit_ptr(box_ptr, "s1_box_take_field");
    int64_t *ws = (int64_t *)(uintptr_t)box_ptr;
    const S1RcHdr *h = s1_chdr(ws);
    uint32_t kind = s1_hdr_kind(h);
    int is_rc = 0;
    if (kind == S1_KIND_BOX) {
        if ((uint64_t)fpos >= (uint64_t)s1_hdr_aux(h)) return 0;
        is_rc = (uint64_t)fpos < 48u && (((s1_hdr_hi48(h) >> (uint32_t)fpos) & 1u) != 0u);
    } else if (kind == S1_KIND_BOX_BIG) {
        size_t nw = (size_t)s1_hdr_hi48(h);
        if ((size_t)fpos >= nw) return 0;
        const uint64_t *bm = (const uint64_t *)(ws + nw);
        is_rc = (int)((bm[(size_t)fpos >> 6] >> ((size_t)fpos & 63u)) & 1u);
    } else if (kind == S1_KIND_PAIR) {
        if (fpos >= 2) return 0;
        is_rc = (fpos == 0)
            ? (s1_hdr_aux(h) == S1_PAIR_W0_RC || s1_hdr_aux(h) == S1_PAIR_BOTH_RC)
            : s1_pair_w1_is_rc(h, ws);
    } else {
        if (s1_rt_strict_on()) {
            s1_strict_trap("s1_box_take_field", "non-box kind in s1_box_take_field", (uintptr_t)box_ptr, (uint64_t)kind);
        }
        return 0;
    }
    int64_t val = ws[fpos];
    if (is_rc && s1_is_unique(ws)) {
        ws[fpos] = 0;
        return val;
    }
    s1_dup_elem(val, (uint32_t)is_rc);
    return val;
}

/* Perceus `rc == 1` in-place struct/record `with` update.
 * Ownership: `src_ptr` OWNED, `val_w` OWNED; returns OWNED updated box. */
static S1_NOINLINE int64_t s1_box_set_slow(
    int64_t src_ptr,
    int64_t nwords,
    int64_t fpos,
    int64_t val_w
) {
    if (src_ptr == 0 || nwords <= 0) {
        if (src_ptr != 0) s1_rc_drop(src_ptr);
        int64_t dst = s1_box_alloc_zeroed(nwords > 0 ? nwords : 1, 0);
        if (fpos >= 0 && fpos < (nwords > 0 ? nwords : 1)) {
            ((int64_t *)(uintptr_t)dst)[fpos] = val_w;
        }
        return dst;
    }
    if (fpos < 0 || fpos >= nwords) {
        return src_ptr;
    }
    if (s1_rt_strict_on()) {
        s1_strict_audit_ptr(src_ptr, "s1_box_set");
        uint32_t bk = s1_hdr_kind(s1_chdr((const void *)(uintptr_t)src_ptr));
        if (bk != S1_KIND_BOX && bk != S1_KIND_BOX_BIG) {
            s1_strict_trap("s1_box_set", "non-box kind in s1_box_set", (uintptr_t)src_ptr, (uint64_t)bk);
        }
    }
    int64_t *src = (int64_t *)(uintptr_t)src_ptr;
    S1RcHdr *h = s1_hdr(src);
    if (h->rc == 1u) {
        int64_t old = src[fpos];
        src[fpos] = val_w;
        s1_drop_elem(old, (uint32_t)s1_box_slot_is_rc(h, src, (uint32_t)fpos));
        return src_ptr;
    }
    uint32_t kind = s1_hdr_kind(h);
    size_t nw = (size_t)nwords;
    int64_t *dst = NULL;
    if (kind == S1_KIND_BOX_BIG) {
        size_t bm_words = (nw + 63u) / 64u;
        dst = (int64_t *)s1_rc_alloc_raw_slow((nw + bm_words) * 8u, h->meta);
        memcpy(dst, src, (nw + bm_words) * 8u);
        const uint64_t *bm = (const uint64_t *)(dst + nw);
        for (uint32_t k = 0u; k < (uint32_t)nw; ++k) {
            if (k != (uint32_t)fpos) {
                s1_dup_elem(dst[k], (uint32_t)((bm[k >> 6] >> (k & 63u)) & 1u));
            }
        }
    } else {
        dst = (int64_t *)(nw < S1_NODE_SLAB_CLASSES
            ? s1_slab_alloc_cls((uint32_t)nw, h->meta)
            : s1_rc_alloc_raw_slow(nw * 8u, h->meta));
        memcpy(dst, src, nw * 8u);
        for (uint32_t k = 0u; k < (uint32_t)nw; ++k) {
            if (k != (uint32_t)fpos) s1_dup_elem(dst[k], (uint32_t)s1_box_slot_is_rc(h, dst, k));
        }
    }
    dst[fpos] = val_w;
    s1_rc_drop(src_ptr);
    return (int64_t)(uintptr_t)dst;
}

static S1_NOINLINE int64_t s1_box_set_drop_old_rc(int64_t src_ptr, int64_t old) {
    s1_rc_drop_zero_fast((void *)(uintptr_t)old);
    return src_ptr;
}

int64_t s1_box_set(int64_t src_ptr, int64_t nwords, int64_t fpos, int64_t val_w) {
    if (__builtin_expect(
            src_ptr > g_s1_fast_ptr_floor && nwords > 0 && (uint64_t)fpos < (uint64_t)nwords,
            1)) {
        int64_t *src = (int64_t *)(uintptr_t)src_ptr;
        S1RcHdr *h = s1_hdr(src);
        if (__builtin_expect(h->rc == 1u, 1)) {
            uint64_t meta = h->meta;
            if (__builtin_expect((meta & 7u) == S1_KIND_BOX, 1)) {
                int64_t old = src[fpos];
                src[fpos] = val_w;
                if (__builtin_expect((uint32_t)fpos < 48u && (((meta >> 16) >> (uint32_t)fpos) & 1u) != 0u, 0)) {
                    if (old != 0) {
                        S1RcHdr *oh = s1_hdr((void *)(uintptr_t)old);
#if S1_X86_64_GNU_ASM
                        __asm__ goto(
                            "cmpq $1, %0\n\t"
                            "je %l[bset_old_one]\n\t"
                            "jl %l[bset_old_done]\n\t"
                            "subq $1, %0"
                            :
                            : "m"(oh->rc)
                            : "cc", "memory"
                            : bset_old_one, bset_old_done
                        );
                        goto bset_old_done;
                    bset_old_one:
                        return s1_box_set_drop_old_rc(src_ptr, old);
                    bset_old_done:;
#else
                        if (__builtin_expect((int64_t)oh->rc > 1, 1)) {
                            oh->rc -= 1u;
                            return src_ptr;
                        }
                        if (oh->rc == 1u) return s1_box_set_drop_old_rc(src_ptr, old);
                        if (oh->rc != S1_RC_IMMORTAL) oh->rc -= 1u;
#endif
                    }
                } else if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
                    s1_int_drop(old);
                }
                return src_ptr;
            }
        }
    }
    return s1_box_set_slow(src_ptr, nwords, fpos, val_w);
}

int64_t s1_box_clone(int64_t src_ptr, int64_t nwords) {
    if (nwords <= 0) return s1_box_alloc_zeroed(1, 0);
    if (src_ptr == 0) return s1_box_alloc_zeroed(nwords, 0);
    if (s1_rt_strict_on()) {
        s1_strict_audit_ptr(src_ptr, "s1_box_clone");
        uint32_t bk = s1_hdr_kind(s1_chdr((const void *)(uintptr_t)src_ptr));
        if (bk != S1_KIND_BOX && bk != S1_KIND_BOX_BIG) {
            s1_strict_trap("s1_box_clone", "non-box kind in s1_box_clone", (uintptr_t)src_ptr, (uint64_t)bk);
        }
    }
    int64_t *src = (int64_t *)(uintptr_t)src_ptr;
    const S1RcHdr *h = s1_chdr(src);
    size_t nw = (size_t)nwords;
    if (s1_hdr_kind(h) == S1_KIND_BOX_BIG) {
        size_t bm_words = (nw + 63u) / 64u;
        int64_t *dst = (int64_t *)s1_rc_alloc_raw_slow((nw + bm_words) * 8u, h->meta);
        memcpy(dst, src, (nw + bm_words) * 8u);
        const uint64_t *bm = (const uint64_t *)(dst + nw);
        for (uint32_t k = 0u; k < (uint32_t)nw; ++k) {
            s1_dup_elem(dst[k], (uint32_t)((bm[k >> 6] >> (k & 63u)) & 1u));
        }
        return (int64_t)(uintptr_t)dst;
    }
    int64_t *dst = (int64_t *)(nw < S1_NODE_SLAB_CLASSES
        ? s1_slab_alloc_cls((uint32_t)nw, h->meta)
        : s1_rc_alloc_raw_slow(nw * 8u, h->meta));
    memcpy(dst, src, nw * 8u);
    for (uint32_t k = 0u; k < (uint32_t)nw; ++k) s1_dup_elem(dst[k], (uint32_t)s1_box_slot_is_rc(h, dst, k));
    return (int64_t)(uintptr_t)dst;
}

/* Packed pair RC flags: low 4 bits = mode (0..6), bits 4..35 = tag if mode 6. */
static S1_NOINLINE int64_t s1_box_pair_rc_slow(int64_t a, int64_t b, int64_t rc_enc) {
    uint32_t mode = (uint32_t)(rc_enc & 0xFu);
    uint64_t hi = (uint64_t)((uint64_t)rc_enc >> 4);
    uint64_t meta = s1_meta_pack(S1_KIND_PAIR, mode, hi);
    int64_t *p = (int64_t *)s1_rc_alloc_raw_slow(16u, meta);
    p[0] = a;
    p[1] = b;
    return (int64_t)(uintptr_t)p;
}

int64_t s1_box_pair_rc(int64_t a, int64_t b, int64_t rc_enc) {
    int64_t *p = (int64_t *)s1_cache_pop(&g_s1_node_hot[2u], &g_s1_node_slab[2u]);
    if (__builtin_expect(p == NULL, 0)) return s1_box_pair_rc_slow(a, b, rc_enc);
    uint64_t mode = (uint64_t)(rc_enc & 0xFu);
    uint64_t hi = (uint64_t)rc_enc >> 4;
    s1_hdr(p)->meta = (hi << 16) + (mode << 3) + S1_KIND_PAIR;
    p[0] = a;
    p[1] = b;
    return (int64_t)(uintptr_t)p;
}

int64_t s1_box_pair_taglist(int64_t a, int64_t b, int64_t list_ptr, int64_t is_neg) {
    uint32_t mode = is_neg ? S1_PAIR_TAG_NOTIN : S1_PAIR_TAG_IN;
    uint64_t meta = s1_meta_pack(S1_KIND_PAIR, mode, (uint64_t)(uintptr_t)list_ptr);
    int64_t *p = (int64_t *)s1_slab_alloc_cls(2u, meta);
    p[0] = a; p[1] = b;
    return (int64_t)(uintptr_t)p;
}

int64_t s1_box_pair(int64_t a, int64_t b) {
    int64_t *p = (int64_t *)s1_cache_pop(&g_s1_node_hot[2u], &g_s1_node_slab[2u]);
    if (__builtin_expect(p == NULL, 0)) return s1_box_pair_rc_slow(a, b, S1_PAIR_NONE);
    s1_hdr(p)->meta = S1_KIND_PAIR;
    p[0] = a;
    p[1] = b;
    return (int64_t)(uintptr_t)p;
}

/* --- 2. UTF-8 Strings & Bytes (exact `.rodata` inline layout with 16B immortal header) --- */
static const struct { S1RcHdr hdr; int64_t len; uint8_t bytes[8]; } g_empty_str_obj = {
    { S1_RC_IMMORTAL, S1_KIND_STR | S1_STR_META_ASCII }, 0, {0}
};
#define g_empty_str_ptr ((const S1Str *)(const void *)&g_empty_str_obj.len)

S1_INLINE int s1_bytes_is_ascii(const uint8_t *p, int64_t n) {
    int64_t i = 0;
    uint64_t acc = 0ULL;
    while (i + 8 <= n) {
        uint64_t w = 0ULL;
        memcpy(&w, p + i, 8u);
        acc |= w;
        i += 8;
    }
    if ((acc & 0x8080808080808080ULL) != 0ULL) return 0;
    for (; i < n; ++i) {
        if (p[i] >= 0x80u) return 0;
    }
    return 1;
}

static S1_NOINLINE int s1_str_is_ascii_immortal_slow(const S1Str *s) {
    if (s == g_s1_ro_ascii_ptr) return g_s1_ro_ascii_val;
    int asc = s->len >= 0 ? s1_bytes_is_ascii(s->bytes, s->len) : 1;
    g_s1_ro_ascii_ptr = s;
    g_s1_ro_ascii_val = asc;
    return asc;
}

S1_INLINE int s1_str_is_ascii(const S1Str *s) {
    const S1RcHdr *h = s1_chdr(s);
    if (__builtin_expect((h->meta & S1_STR_META_ASCII) != 0u, 1)) return 1;
    if (__builtin_expect(h->rc == S1_RC_IMMORTAL, 0)) {
        return s1_str_is_ascii_immortal_slow(s);
    }
    return 0;
}

static S1Str *s1_str_alloc_flags(int64_t len, uint64_t extra_meta) {
    if (len <= 0) return (S1Str *)(uintptr_t)g_empty_str_ptr;
    if ((uint64_t)len > SIZE_MAX - sizeof(S1Str) - 1u) s1_oom_abort("s1_str_alloc_flags");
    size_t need = sizeof(S1Str) + (size_t)len + 1u;
    uint32_t cls = s1_str_slab_cls(need);
    S1Str *s = (S1Str *)(cls != 0u
        ? s1_slab_alloc_cls(cls, s1_meta_pack(S1_KIND_STR, 0u, (uint64_t)cls) | extra_meta)
        : s1_rc_alloc_raw_slow(need, s1_meta_pack(S1_KIND_STR, 0u, 0u) | extra_meta));
    s->len = len;
    s->bytes[len] = 0u;
    return s;
}

static S1Str *s1_str_alloc(int64_t len) { return s1_str_alloc_flags(len, 0ULL); }
static S1Str *s1_str_alloc_ascii(int64_t len) { return s1_str_alloc_flags(len, S1_STR_META_ASCII); }

static inline void s1_str_finalize_ascii(S1Str *s) {
    if (s->len > 0 && s1_chdr(s)->rc != S1_RC_IMMORTAL && s1_bytes_is_ascii(s->bytes, s->len)) {
        s1_hdr(s)->meta |= S1_STR_META_ASCII;
    }
}

static const S1Str *s1_as_str(int64_t p) {
    if (p != 0) s1_strict_check_kind(p, S1_KIND_STR, "s1_as_str");
    return p != 0 ? (const S1Str *)(uintptr_t)p : g_empty_str_ptr;
}

int64_t s1_bytes_empty(void) { return (int64_t)(uintptr_t)g_empty_str_ptr; }

int64_t s1_bytes_single(int64_t b) {
    uint8_t ub = (uint8_t)(b & 0xFF);
    S1Str *s = ub < 0x80u ? s1_str_alloc_ascii(1) : s1_str_alloc(1);
    s->bytes[0] = ub;
    return (int64_t)(uintptr_t)s;
}

static S1_NOINLINE int64_t s1_str_concat_slow(int64_t a_ptr, int64_t b_ptr) {
    const S1Str *a = s1_as_str(a_ptr), *b = s1_as_str(b_ptr);
    if (a->len <= 0) {
        if (b->len <= 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
        s1_rc_dup((int64_t)(uintptr_t)b);
        return (int64_t)(uintptr_t)b;
    }
    if (b->len <= 0) { s1_rc_dup((int64_t)(uintptr_t)a); return (int64_t)(uintptr_t)a; }
    int asc = s1_str_is_ascii(a) && s1_str_is_ascii(b);
    S1Str *out = asc ? s1_str_alloc_ascii(a->len + b->len) : s1_str_alloc(a->len + b->len);
    memcpy(out->bytes, a->bytes, (size_t)a->len);
    memcpy(out->bytes + a->len, b->bytes, (size_t)b->len);
    return (int64_t)(uintptr_t)out;
}

int64_t s1_str_concat(int64_t a_ptr, int64_t b_ptr) {
    if (__builtin_expect(g_s1_rt_strict_nz == 0u && a_ptr != 0 && b_ptr != 0, 1)) {
        const S1Str *a = (const S1Str *)(uintptr_t)a_ptr;
        const S1Str *b = (const S1Str *)(uintptr_t)b_ptr;
        int64_t al = a->len, bl = b->len;
        if (__builtin_expect(al <= 0, 0)) {
            if (bl <= 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
            S1RcHdr *bh = s1_hdr((void *)(uintptr_t)b_ptr);
            if (__builtin_expect(bh->rc != S1_RC_IMMORTAL, 1)) bh->rc += 1u;
            return b_ptr;
        }
        if (__builtin_expect(bl <= 0, 0)) {
            S1RcHdr *ah = s1_hdr((void *)(uintptr_t)a_ptr);
            if (__builtin_expect(ah->rc != S1_RC_IMMORTAL, 1)) ah->rc += 1u;
            return a_ptr;
        }
        int64_t tot = al + bl;
        int asc = s1_str_is_ascii(a) && s1_str_is_ascii(b);
        S1Str *out = asc ? s1_str_alloc_ascii(tot) : s1_str_alloc(tot);
        memcpy(out->bytes, a->bytes, (size_t)al);
        memcpy(out->bytes + al, b->bytes, (size_t)bl);
        return (int64_t)(uintptr_t)out;
    }
    return s1_str_concat_slow(a_ptr, b_ptr);
}

static S1_NOINLINE int64_t s1_str_eq_long(const uint8_t *a, const uint8_t *b, size_t n) {
    return memcmp(a, b, n) == 0 ? 1 : 0;
}

static S1_NOINLINE int64_t s1_str_eq_slow(int64_t a_ptr, int64_t b_ptr) {
    const S1Str *a = s1_as_str(a_ptr), *b = s1_as_str(b_ptr);
    int64_t n = a->len;
    if (n != b->len) return 0;
    if (n <= 0) return 1;
    if (n >= 8) {
        uint64_t wa, wb;
        memcpy(&wa, a->bytes, 8u);
        memcpy(&wb, b->bytes, 8u);
        if (wa != wb) return 0;
        if (n == 8) return 1;
        return memcmp(a->bytes + 8, b->bytes + 8, (size_t)(n - 8)) == 0 ? 1 : 0;
    }
    return memcmp(a->bytes, b->bytes, (size_t)n) == 0 ? 1 : 0;
}

int64_t s1_str_eq(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == b_ptr) return 1;
    if (__builtin_expect(g_s1_rt_strict_nz == 0u && a_ptr != 0 && b_ptr != 0, 1)) {
        const S1Str *a = (const S1Str *)(uintptr_t)a_ptr;
        const S1Str *b = (const S1Str *)(uintptr_t)b_ptr;
        int64_t n = a->len;
        if (n != b->len) return 0;
        if (__builtin_expect(n <= 0, 0)) return 1;
        const uint8_t *pa = a->bytes, *pb = b->bytes;
        if (n >= 8) {
            uint64_t wa, wb, ta, tb;
            memcpy(&wa, pa, 8u);
            memcpy(&wb, pb, 8u);
            if (wa != wb) return 0;
            memcpy(&ta, pa + n - 8, 8u);
            memcpy(&tb, pb + n - 8, 8u);
            if (ta != tb) return 0;
            if (n <= 16) return 1;
            return s1_str_eq_long(pa + 8, pb + 8, (size_t)(n - 16));
        }
        if (n >= 4) {
            uint32_t wa, wb, ta, tb;
            memcpy(&wa, pa, 4u);
            memcpy(&wb, pb, 4u);
            memcpy(&ta, pa + n - 4, 4u);
            memcpy(&tb, pb + n - 4, 4u);
            return ((wa ^ wb) | (ta ^ tb)) == 0u ? 1 : 0;
        }
        if (n >= 2) {
            uint16_t wa, wb;
            memcpy(&wa, pa, 2u);
            memcpy(&wb, pb, 2u);
            return wa == wb && pa[n - 1] == pb[n - 1] ? 1 : 0;
        }
        return pa[0] == pb[0] ? 1 : 0;
    }
    return s1_str_eq_slow(a_ptr, b_ptr);
}

static inline int s1_str_cmp_fast_nonnull(const S1Str *a, const S1Str *b) {
    int64_t al = a->len, bl = b->len;
    int64_t mn = al < bl ? al : bl;
    if (__builtin_expect(mn >= 8, 1)) {
        const uint8_t *pa = a->bytes, *pb = b->bytes;
#if S1_LITTLE_ENDIAN
        uint64_t wa, wb;
        memcpy(&wa, pa, 8u);
        memcpy(&wb, pb, 8u);
        if (__builtin_expect(wa != wb, 1)) {
            return __builtin_bswap64(wa) < __builtin_bswap64(wb) ? -1 : 1;
        }
        if (mn > 8) {
            if (mn <= 16) {
                uint64_t ta, tb;
                memcpy(&ta, pa + mn - 8, 8u);
                memcpy(&tb, pb + mn - 8, 8u);
                if (ta != tb) {
                    return __builtin_bswap64(ta) < __builtin_bswap64(tb) ? -1 : 1;
                }
            } else {
                int c = memcmp(pa + 8, pb + 8, (size_t)(mn - 8));
                if (c != 0) return c < 0 ? -1 : 1;
            }
        }
#else
        int c = memcmp(pa, pb, (size_t)mn);
        if (c != 0) return c < 0 ? -1 : 1;
#endif
        return (al > bl) - (al < bl);
    }
    if (mn > 0) {
        const uint8_t *pa = a->bytes, *pb = b->bytes;
#if S1_LITTLE_ENDIAN
        if (mn >= 4) {
            uint32_t wa, wb;
            memcpy(&wa, pa, 4u);
            memcpy(&wb, pb, 4u);
            if (wa != wb) {
                return __builtin_bswap32(wa) < __builtin_bswap32(wb) ? -1 : 1;
            }
            if (mn > 4) {
                uint32_t ta, tb;
                memcpy(&ta, pa + mn - 4, 4u);
                memcpy(&tb, pb + mn - 4, 4u);
                if (ta != tb) {
                    return __builtin_bswap32(ta) < __builtin_bswap32(tb) ? -1 : 1;
                }
            }
            return (al > bl) - (al < bl);
        }
        if (pa[0] != pb[0]) return pa[0] < pb[0] ? -1 : 1;
        if (mn >= 2) {
            if (pa[1] != pb[1]) return pa[1] < pb[1] ? -1 : 1;
            if (mn == 3 && pa[2] != pb[2]) return pa[2] < pb[2] ? -1 : 1;
        }
#else
        int c = memcmp(pa, pb, (size_t)mn);
        if (c != 0) return c < 0 ? -1 : 1;
#endif
    }
    return (al > bl) - (al < bl);
}

typedef struct S1StrKeyPref {
    const S1Str *s;
    int64_t len;
    uint64_t w0;
    uint64_t w0_be;
} S1StrKeyPref;

S1_INLINE S1StrKeyPref s1_str_key_pref_init(const S1Str *s) {
    S1StrKeyPref p;
    p.s = s;
    p.len = s->len;
    p.w0 = 0u;
    p.w0_be = 0u;
#if S1_LITTLE_ENDIAN
    if (p.len >= 8) {
        memcpy(&p.w0, s->bytes, 8u);
        p.w0_be = __builtin_bswap64(p.w0);
    }
#endif
    return p;
}

S1_INLINE int s1_str_cmp_pref(const S1StrKeyPref *ka, const S1Str *b) {
    if (ka->s == b) return 0;
#if S1_LITTLE_ENDIAN
    int64_t al = ka->len;
    int64_t bl = b->len;
    if (__builtin_expect(al >= 8 && bl >= 8, 1)) {
        uint64_t wb;
        memcpy(&wb, b->bytes, 8u);
        if (__builtin_expect(ka->w0 != wb, 1)) {
            return ka->w0_be < __builtin_bswap64(wb) ? -1 : 1;
        }
        int64_t mn = al < bl ? al : bl;
        if (mn > 8) {
            if (mn <= 16) {
                uint64_t ta, tb;
                memcpy(&ta, ka->s->bytes + mn - 8, 8u);
                memcpy(&tb, b->bytes + mn - 8, 8u);
                if (ta != tb) {
                    return __builtin_bswap64(ta) < __builtin_bswap64(tb) ? -1 : 1;
                }
            } else {
                const uint8_t *ap = (const uint8_t *)(uintptr_t)ka->s->bytes;
                const uint8_t *bp = (const uint8_t *)(uintptr_t)b->bytes;
                int c = (ka->s->len >= mn && b->len >= mn) ? memcmp(ap + 8, bp + 8, (size_t)(mn - 8)) : 0;
                if (c != 0) return c < 0 ? -1 : 1;
            }
        }
        return (al > bl) - (al < bl);
    }
#endif
    return s1_str_cmp_fast_nonnull(ka->s, b);
}

static S1_NOINLINE int64_t s1_str_cmp_slow(int64_t a_ptr, int64_t b_ptr) {
    const S1Str *a = s1_as_str(a_ptr), *b = s1_as_str(b_ptr);
    return (int64_t)s1_str_cmp_fast_nonnull(a, b);
}

int64_t s1_str_cmp(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == b_ptr) return 0;
    if (__builtin_expect(g_s1_rt_strict_nz == 0u && a_ptr != 0 && b_ptr != 0, 1)) {
        const S1Str *a = (const S1Str *)(uintptr_t)a_ptr;
        const S1Str *b = (const S1Str *)(uintptr_t)b_ptr;
        int64_t al = a->len, bl = b->len;
        if (__builtin_expect(al > 0 && bl > 0 && a->bytes[0] != b->bytes[0], 1)) {
            return a->bytes[0] < b->bytes[0] ? -1 : 1;
        }
        return (int64_t)s1_str_cmp_fast_nonnull(a, b);
    }
    return s1_str_cmp_slow(a_ptr, b_ptr);
}

static S1_NOINLINE S1Word s1_str_byte_at_slow(int64_t s_ptr, int64_t idx, int64_t oob_tag) {
    const S1Str *s = s1_as_str(s_ptr);
    if (idx < 0 || idx >= s->len) { S1Word w = {oob_tag, 0}; return w; }
    S1Word w = {0, (int64_t)s->bytes[idx]};
    return w;
}

S1Word s1_str_byte_at(int64_t s_ptr, int64_t idx, int64_t oob_tag) {
    if (__builtin_expect(s_ptr > g_s1_strict_ptr_floor, 1)) {
        const S1Str *s = (const S1Str *)(uintptr_t)s_ptr;
        if (__builtin_expect(idx >= 0 && idx < s->len, 1)) {
            S1Word w = {0, (int64_t)s->bytes[idx]};
            return w;
        }
        S1Word w = {oob_tag, 0};
        return w;
    }
    return s1_str_byte_at_slow(s_ptr, idx, oob_tag);
}

static S1_NOINLINE int64_t s1_str_byte_at_unchecked_slow(int64_t s_ptr, int64_t idx) {
    const S1Str *s = s1_as_str(s_ptr);
    if (idx < 0 || idx >= s->len) return 0;
    return (int64_t)s->bytes[idx];
}

int64_t s1_str_byte_at_unchecked(int64_t s_ptr, int64_t idx) {
    if (__builtin_expect(s_ptr > g_s1_strict_ptr_floor, 1)) {
        const S1Str *s = (const S1Str *)(uintptr_t)s_ptr;
        return __builtin_expect(idx >= 0 && idx < s->len, 1) ? (int64_t)s->bytes[idx] : 0;
    }
    return s1_str_byte_at_unchecked_slow(s_ptr, idx);
}

static inline int64_t s1_utf8_char_width(uint8_t b0) {
    if (b0 < 0x80u) return 1;
    if (b0 < 0xE0u) return 2;
    if (b0 < 0xF0u) return 3;
    return 4;
}

int64_t s1_str_char_len(int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    int64_t n = s->len;
    if (__builtin_expect(n <= 0, 0)) return 0;
    if (__builtin_expect(s1_str_is_ascii(s), 1)) return n;
    const uint8_t *p = s->bytes;
    int64_t i = 0;
    int64_t cnt = 0;
    while (i + 8 <= n) {
        uint64_t w = 0u;
        memcpy(&w, p + i, 8u);
        if ((w & 0x8080808080808080ULL) == 0ULL) {
            cnt += 8;
            i += 8;
            continue;
        }
        for (int64_t k = 0; k < 8; ++k) {
            if ((p[i + k] & 0xC0u) != 0x80u) cnt += 1;
        }
        i += 8;
    }
    for (; i < n; ++i) {
        if ((p[i] & 0xC0u) != 0x80u) cnt += 1;
    }
    return cnt;
}

S1Word s1_str_char_at(int64_t s_ptr, int64_t idx, int64_t oob_tag) {
    const S1Str *s = __builtin_expect(s_ptr > g_s1_strict_ptr_floor, 1)
        ? (const S1Str *)(uintptr_t)s_ptr
        : s1_as_str(s_ptr);
    if (__builtin_expect(idx < 0 || s->len <= 0, 0)) { S1Word w = {oob_tag, 0}; return w; }
    if (__builtin_expect(s1_str_is_ascii(s), 1)) {
        if (__builtin_expect(idx >= s->len, 0)) { S1Word w = {oob_tag, 0}; return w; }
        S1Str *out = s1_str_alloc_ascii(1);
        out->bytes[0] = s->bytes[idx];
        S1Word w = {0, (int64_t)(uintptr_t)out};
        return w;
    }
    int64_t off = 0, cur = 0;
    while (off < s->len) {
        int64_t cw = s1_utf8_char_width(s->bytes[off]);
        if (off + cw > s->len) cw = s->len - off;
        if (cur == idx) {
            int asc = (cw == 1 && s->bytes[off] < 0x80u);
            S1Str *out = asc ? s1_str_alloc_ascii(1) : s1_str_alloc(cw);
            memcpy(out->bytes, s->bytes + off, (size_t)cw);
            S1Word w = {0, (int64_t)(uintptr_t)out};
            return w;
        }
        off += cw;
        cur += 1;
    }
    S1Word w = {oob_tag, 0};
    return w;
}

int64_t s1_str_char_at_unchecked(int64_t s_ptr, int64_t idx) {
    S1Word w = s1_str_char_at(s_ptr, idx, 1);
    return w.tag == 0 ? w.val : (int64_t)(uintptr_t)g_empty_str_ptr;
}

int64_t s1_bytes_slice(int64_t s_ptr, int64_t lo, int64_t hi) {
    const S1Str *s = __builtin_expect(s_ptr > g_s1_strict_ptr_floor, 1)
        ? (const S1Str *)(uintptr_t)s_ptr
        : s1_as_str(s_ptr);
    if (s->len <= 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    lo = s1_idx_clamp_i64(lo);
    hi = s1_idx_clamp_i64(hi);
    if (lo < 0) lo = 0;
    if (hi > s->len) hi = s->len;
    if (lo >= hi) return (int64_t)(uintptr_t)g_empty_str_ptr;
    if (lo == 0 && hi == s->len) {
        if (__builtin_expect(g_s1_rt_strict_nz == 0u, 1)) {
            S1RcHdr *sh = s1_hdr((void *)(uintptr_t)s);
            if (__builtin_expect(sh->rc != S1_RC_IMMORTAL, 1)) sh->rc += 1u;
        } else {
            s1_rc_dup((int64_t)(uintptr_t)s);
        }
        return (int64_t)(uintptr_t)s;
    }
    int asc = (s1_chdr(s)->meta & S1_STR_META_ASCII) != 0u;
    S1Str *out = asc ? s1_str_alloc_ascii(hi - lo) : s1_str_alloc(hi - lo);
    memcpy(out->bytes, s->bytes + lo, (size_t)(hi - lo));
    return (int64_t)(uintptr_t)out;
}

int64_t s1_str_slice(int64_t s_ptr, int64_t lo, int64_t hi) {
    const S1Str *s = __builtin_expect(s_ptr > g_s1_strict_ptr_floor, 1)
        ? (const S1Str *)(uintptr_t)s_ptr
        : s1_as_str(s_ptr);
    lo = s1_idx_clamp_i64(lo);
    hi = s1_idx_clamp_i64(hi);
    if (lo < 0) lo = 0;
    int64_t slen = s->len;
    if (hi <= lo || slen <= 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    const uint8_t *p = s->bytes;
    if (__builtin_expect(s1_str_is_ascii(s), 1)) {
        if (hi > slen) hi = slen;
        if (lo >= hi) return (int64_t)(uintptr_t)g_empty_str_ptr;
        if (lo == 0 && hi == slen) {
            if (__builtin_expect(g_s1_rt_strict_nz == 0u, 1)) {
                S1RcHdr *sh = s1_hdr((void *)(uintptr_t)s);
                if (__builtin_expect(sh->rc != S1_RC_IMMORTAL, 1)) sh->rc += 1u;
            } else {
                s1_rc_dup((int64_t)(uintptr_t)s);
            }
            return (int64_t)(uintptr_t)s;
        }
        S1Str *out = s1_str_alloc_ascii(hi - lo);
        memcpy(out->bytes, p + lo, (size_t)(hi - lo));
        return (int64_t)(uintptr_t)out;
    }
    int64_t off = 0, cur = 0, b_lo = -1, b_hi = slen;
    while (off + 8 <= slen) {
        uint64_t w = 0u;
        memcpy(&w, p + off, 8u);
        if ((w & 0x8080808080808080ULL) != 0ULL) break;
        if (b_lo < 0 && lo < cur + 8) b_lo = off + (lo - cur);
        if (hi <= cur + 8) { b_hi = off + (hi - cur); goto done_scan; }
        off += 8;
        cur += 8;
    }
    while (off < slen) {
        if (cur == lo) b_lo = off;
        if (cur == hi) { b_hi = off; break; }
        int64_t cw = s1_utf8_char_width(p[off]);
        if (off + cw > slen) cw = slen - off;
        off += cw;
        cur += 1;
    }
done_scan:
    if (b_lo < 0 || b_lo >= b_hi) return (int64_t)(uintptr_t)g_empty_str_ptr;
    if (b_lo == 0 && b_hi == slen) {
        if (__builtin_expect(g_s1_rt_strict_nz == 0u, 1)) {
            S1RcHdr *sh = s1_hdr((void *)(uintptr_t)s);
            if (__builtin_expect(sh->rc != S1_RC_IMMORTAL, 1)) sh->rc += 1u;
        } else {
            s1_rc_dup((int64_t)(uintptr_t)s);
        }
        return (int64_t)(uintptr_t)s;
    }
    S1Str *out = s1_str_alloc(b_hi - b_lo);
    memcpy(out->bytes, p + b_lo, (size_t)(b_hi - b_lo));
    s1_str_finalize_ascii(out);
    return (int64_t)(uintptr_t)out;
}

int64_t s1_str_trim(int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    int64_t lo = 0, hi = s->len;
    if (hi <= 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    while (lo < hi) {
        uint8_t c = s->bytes[lo];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == 0x0b || c == 0x0c) lo += 1;
        else break;
    }
    while (hi > lo) {
        uint8_t c = s->bytes[hi - 1];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == 0x0b || c == 0x0c) hi -= 1;
        else break;
    }
    if (lo >= hi) return (int64_t)(uintptr_t)g_empty_str_ptr;
    if (lo == 0 && hi == s->len) {
        s1_rc_dup((int64_t)(uintptr_t)s);
        return (int64_t)(uintptr_t)s;
    }
    int asc = s1_str_is_ascii(s);
    S1Str *out = asc ? s1_str_alloc_ascii(hi - lo) : s1_str_alloc(hi - lo);
    memcpy(out->bytes, s->bytes + lo, (size_t)(hi - lo));
    if (!asc) s1_str_finalize_ascii(out);
    return (int64_t)(uintptr_t)out;
}

static inline int64_t s1_canon_f64_bits(double x) {
    if (x != x) return (int64_t)0x7FF8000000000000ULL;
    int64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static uint64_t s1_int_to_u64_bits(int64_t v);

int64_t s1_f64_to_bits(double x) { return s1_canon_f64_bits(x); }

double s1_f64_from_bits(int64_t bits) {
    uint64_t u = __builtin_expect(g_s1_slow_flags == 0u, 1)
        ? (uint64_t)bits
        : s1_int_to_u64_bits(bits);
    if ((u & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) {
        u = 0x7FF8000000000000ULL;
    }
    double x = 0.0;
    memcpy(&x, &u, sizeof(x));
    return x;
}

/* Returns 2 for valid pure-ASCII, 1 for valid UTF-8 with non-ASCII bytes, 0 for invalid UTF-8. */
static int s1_valid_utf8(const uint8_t *p, int64_t n) {
    int64_t i = 0;
    int has_non_ascii = 0;
    while (i < n) {
        if (i + 8 <= n) {
            uint64_t w = 0u;
            memcpy(&w, p + i, 8u);
            if ((w & 0x8080808080808080ULL) == 0ULL) {
                i += 8;
                continue;
            }
        }
        uint8_t b0 = p[i];
        if (b0 < 0x80u) { i += 1; }
        else if (b0 >= 0xC2u && b0 <= 0xDFu) {
            if (i + 1 >= n || (p[i + 1] & 0xC0u) != 0x80u) return 0;
            has_non_ascii = 1;
            i += 2;
        } else if (b0 >= 0xE0u && b0 <= 0xEFu) {
            if (i + 2 >= n) return 0;
            uint8_t b1 = p[i + 1], b2 = p[i + 2];
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u) return 0;
            if ((b0 == 0xE0u && b1 < 0xA0u) || (b0 == 0xEDu && b1 >= 0xA0u)) return 0;
            has_non_ascii = 1;
            i += 3;
        } else if (b0 >= 0xF0u && b0 <= 0xF4u) {
            if (i + 3 >= n) return 0;
            uint8_t b1 = p[i + 1], b2 = p[i + 2], b3 = p[i + 3];
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) return 0;
            if ((b0 == 0xF0u && b1 < 0x90u) || (b0 == 0xF4u && b1 > 0x8Fu)) return 0;
            has_non_ascii = 1;
            i += 4;
        } else { return 0; }
    }
    return has_non_ascii ? 1 : 2;
}

S1Word s1_str_from_bytes(int64_t bs_ptr, int64_t bad_tag) {
    const S1Str *bs = s1_as_str(bs_ptr);
    if (bs->len < 0) { S1Word w = {bad_tag, 0}; return w; }
    if ((s1_chdr(bs)->meta & S1_STR_META_ASCII) == 0u) {
        int u8 = s1_valid_utf8(bs->bytes, bs->len);
        if (u8 == 0) { S1Word w = {bad_tag, 0}; return w; }
        if (u8 == 2 && s1_chdr(bs)->rc != S1_RC_IMMORTAL) {
            s1_hdr((void *)(uintptr_t)bs)->meta |= S1_STR_META_ASCII;
        }
    }
    s1_rc_dup((int64_t)(uintptr_t)bs);
    S1Word w = {0, (int64_t)(uintptr_t)bs};
    return w;
}

int64_t s1_str_from_codepoint(int64_t cp) {
    if (cp < 0 || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return (int64_t)(uintptr_t)g_empty_str_ptr;
    if (cp < 0x80) { S1Str *s = s1_str_alloc_ascii(1); s->bytes[0] = (uint8_t)cp; return (int64_t)(uintptr_t)s; }
    if (cp < 0x800) {
        S1Str *s = s1_str_alloc(2);
        s->bytes[0] = (uint8_t)(0xC0 | (cp >> 6)); s->bytes[1] = (uint8_t)(0x80 | (cp & 0x3F));
        return (int64_t)(uintptr_t)s;
    }
    if (cp < 0x10000) {
        S1Str *s = s1_str_alloc(3);
        s->bytes[0] = (uint8_t)(0xE0 | (cp >> 12));
        s->bytes[1] = (uint8_t)(0x80 | ((cp >> 6) & 0x3F));
        s->bytes[2] = (uint8_t)(0x80 | (cp & 0x3F));
        return (int64_t)(uintptr_t)s;
    }
    S1Str *s = s1_str_alloc(4);
    s->bytes[0] = (uint8_t)(0xF0 | (cp >> 18)); s->bytes[1] = (uint8_t)(0x80 | ((cp >> 12) & 0x3F));
    s->bytes[2] = (uint8_t)(0x80 | ((cp >> 6) & 0x3F)); s->bytes[3] = (uint8_t)(0x80 | (cp & 0x3F));
    return (int64_t)(uintptr_t)s;
}

/* --- 3. Persistent 8-way Vector Trie (`[T]`, Perceus RC + `rc == 1` In-Place Reuse) --- */
static const struct { S1RcHdr hdr; S1Arr arr; } g_empty_arr_obj = {
    { S1_RC_IMMORTAL, S1_KIND_ARR | S1_ARR_META_FLAT }, { 0, {{0, NULL}} }
};
S1_INLINE int s1_arr_is_flat(const S1Arr *a) {
    return __builtin_expect(
        (s1_chdr(a)->meta & (S1_ARR_META_FLAT | S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) == S1_ARR_META_FLAT,
        1);
}
S1_INLINE int64_t s1_arr_next_cap(int64_t min_cap) {
    if (min_cap <= 4) return 4;
    if ((uint64_t)min_cap > (1ULL << 62)) return min_cap;
    return (int64_t)(1ULL << (64 - __builtin_clzll((uint64_t)(min_cap - 1))));
}
static S1_NOINLINE S1Arr *s1_arr_alloc_flat_slow(
    int64_t len,
    int64_t cap,
    uint32_t elem_rc,
    uint32_t extra_aux
) {
    if (cap < len) cap = s1_arr_next_cap(len);
    else if (cap > 0 && (cap < 4 || (((uint64_t)cap & ((uint64_t)cap - 1u)) != 0u))) cap = s1_arr_next_cap(cap);
    int64_t *data = cap > 0 ? s1_flat_buf_alloc(cap) : NULL;
    uint32_t aux = S1_ARR_AUX_FLAT | (elem_rc & 1u) | (extra_aux & S1_ARR_AUX_SHARED_COW);
    S1Arr *a = (S1Arr *)s1_slab_alloc_cls(
        (uint32_t)(sizeof(S1Arr) / 8u), s1_meta_pack(S1_KIND_ARR, aux, 0u));
    a->len = len;
    a->u.f.cap = cap;
    a->u.f.data = data;
    return a;
}
S1_INLINE S1Arr *s1_arr_alloc_flat(
    int64_t len,
    int64_t cap,
    uint32_t elem_rc,
    uint32_t extra_aux
) {
    if (__builtin_expect(cap >= len && s1_buf_slab_cap_ok(cap), 1)) {
        uint64_t bi = s1_buf_slab_bi_unchecked(cap);
        S1Arr *a = (S1Arr *)s1_cache_pop(&g_s1_farr_hot[bi], &g_s1_farr_slab[bi]);
        if (__builtin_expect(a != NULL, 1)) {
            if (__builtin_expect(g_s1_rt_strict_nz != 0u, 0) && g_s1_rt_strict == 1) {
                s1_strict_audit_farr_pop(a, cap);
            }
            uint32_t mods = (elem_rc & 1u) | (extra_aux & S1_ARR_AUX_SHARED_COW);
            if (__builtin_expect(mods != 0u, 0)) {
                s1_hdr(a)->meta = (uint64_t)S1_KIND_ARR | S1_ARR_META_FLAT | ((uint64_t)mods << 3);
            }
            a->len = len;
            return a;
        }
        const uint32_t acls = (uint32_t)(sizeof(S1Arr) / 8u);
        int64_t *data = (int64_t *)g_s1_buf_hot[bi];
        a = (S1Arr *)g_s1_node_hot[acls];
        if (__builtin_expect(data != NULL && a != NULL, 1)) {
            g_s1_buf_hot[bi] = NULL;
            g_s1_node_hot[acls] = NULL;
            uint32_t aux = S1_ARR_AUX_FLAT | (elem_rc & 1u) | (extra_aux & S1_ARR_AUX_SHARED_COW);
            s1_hdr(a)->meta = (uint64_t)S1_KIND_ARR + ((uint64_t)aux << 3);
            a->len = len;
            a->u.f.cap = cap;
            a->u.f.data = data;
            return a;
        }
        S1Slab *bsl = &g_s1_buf_slab[bi];
        S1Slab *asl = &g_s1_node_slab[acls];
        int from_bhot = (data != NULL);
        if (!from_bhot) data = (int64_t *)bsl->head;
        int from_nhot = (a != NULL);
        if (!from_nhot) a = (S1Arr *)asl->head;
        if (__builtin_expect(data != NULL && a != NULL, 1)) {
            if (from_bhot) { g_s1_buf_hot[bi] = NULL; }
            else { bsl->head = *(void **)data; bsl->rem += 1u; }
            uint32_t aux = S1_ARR_AUX_FLAT | (elem_rc & 1u) | (extra_aux & S1_ARR_AUX_SHARED_COW);
            S1RcHdr *h = s1_hdr(a);
            if (from_nhot) {
                g_s1_node_hot[acls] = NULL;
            } else {
                asl->head = *(void **)h;
                asl->rem += 1u;
                h->rc = 1u;
            }
            h->meta = (uint64_t)S1_KIND_ARR + ((uint64_t)aux << 3);
            a->len = len;
            a->u.f.cap = cap;
            a->u.f.data = data;
            return a;
        }
    }
    return s1_arr_alloc_flat_slow(len, cap, elem_rc, extra_aux);
}
#define g_empty_arr_ptr (&g_empty_arr_obj.arr)

static inline int64_t s1_arr_shift(const S1Arr *a) {
    return (int64_t)(((s1_hdr_aux(s1_chdr(a)) >> 1) & 31u) * 3u);
}
static inline void s1_arr_set_rs(S1Arr *a, S1ArrNode *root, int64_t shift) {
    if (shift < 0 || shift > 60 || (shift % 3) != 0) abort();
    S1RcHdr *h = s1_hdr(a);
    uint32_t erc = s1_hdr_aux(h) & 1u;
    h->meta = s1_meta_pack(S1_KIND_ARR, erc | (((uint32_t)(shift / 3)) << 1), s1_hdr_hi48(h));
    a->u.t.rs = (uintptr_t)root;
}
static inline uint32_t s1_arr_elem_rc(const S1Arr *a) {
    s1_strict_check_kind((int64_t)(uintptr_t)a, S1_KIND_ARR, "s1_arr_elem_rc");
    return s1_hdr_aux(s1_chdr(a)) & 1u;
}
static inline int64_t s1_tail_off(int64_t len) { return len <= 0 ? 0 : (((len - 1) >> 3) << 3); }

S1_INLINE S1ArrNode *s1_arrnode_alloc_uninit(
    uint32_t kind,
    uint32_t elem_rc
) {
    return (S1ArrNode *)s1_slab_alloc_cls(9u, s1_meta_pack(kind, elem_rc & 1u, 0u));
}

static S1ArrNode *s1_leaf_alloc(uint32_t elem_rc) {
    S1ArrNode *n = s1_arrnode_alloc_uninit(S1_KIND_ARR_LEAF, elem_rc);
    memset(n, 0, sizeof(S1ArrNode));
    return n;
}

static S1ArrNode *s1_inner_alloc(uint32_t elem_rc) {
    S1ArrNode *n = s1_arrnode_alloc_uninit(S1_KIND_ARR_INNER, elem_rc);
    memset(n, 0, sizeof(S1ArrNode));
    return n;
}

static S1ArrNode *s1_leaf_clone_rc(const S1ArrNode *src, int64_t used, uint32_t elem_rc) {
    if (src == NULL) return s1_leaf_alloc(elem_rc);
    if (used > 8) used = 8;
    S1ArrNode *n = s1_arrnode_alloc_uninit(S1_KIND_ARR_LEAF, elem_rc);
    memcpy(n->slots, src->slots, (size_t)used * sizeof(int64_t));
    if (used < 8) memset(n->slots + used, 0, (size_t)(8 - used) * sizeof(int64_t));
    n->used = used;
    if (elem_rc != 0u || g_s1_bigint_active != 0) {
        for (int64_t i = 0; i < used; ++i) s1_dup_elem(n->slots[i], elem_rc);
    }
    return n;
}

static S1ArrNode *s1_inner_clone_rc(const S1ArrNode *src, uint32_t elem_rc) {
    if (src == NULL) return s1_inner_alloc(elem_rc);
    S1ArrNode *n = s1_arrnode_alloc_uninit(S1_KIND_ARR_INNER, elem_rc);
    memcpy(n->slots, src->slots, sizeof(n->slots));
    n->used = 0;
    for (int i = 0; i < 8; ++i) {
        if (n->slots[i] != 0) s1_rc_dup(n->slots[i]);
    }
    return n;
}

S1_INLINE uint64_t s1_arr_init_flatten_cd(int64_t len) {
    if (__builtin_expect(len <= 2 || len > S1_ARR_FLATTEN_MAX_LEN, 0)) return 0u;
    if (len <= 4096) return 144u;
    return (uint64_t)len >> 3;
}

static S1Arr *s1_arr_alloc_tree(int64_t len, int64_t shift, S1ArrNode *root, S1ArrNode *tail, uint32_t elem_rc) {
    if (shift < 0 || shift > 60 || (shift % 3) != 0) abort();
    uint32_t aux = (elem_rc & 1u) | (((uint32_t)(shift / 3)) << 1);
    S1Arr *a = (S1Arr *)s1_slab_alloc_cls(
        (uint32_t)(sizeof(S1Arr) / 8u), s1_meta_pack(S1_KIND_ARR, aux, s1_arr_init_flatten_cd(len)));
    a->len = len;
    a->u.t.rs = (uintptr_t)root;
    a->u.t.tail = tail;
    return a;
}

static S1Arr *s1_arr_alloc_inl(int64_t len, int64_t v0, int64_t v1, uint32_t elem_rc) {
    S1Arr *a = (S1Arr *)s1_slab_alloc_cls(
        (uint32_t)(sizeof(S1Arr) / 8u), s1_meta_pack(S1_KIND_ARR, elem_rc & 1u, 0u));
    a->len = len;
    a->u.inl[0] = v0;
    a->u.inl[1] = v1;
    return a;
}

static S1Arr *s1_arr_alloc_wtrie(int64_t len, uint32_t steps, void *root) {
    if (steps > 20u) abort();
    uint32_t aux = S1_ARR_AUX_WIDE_TRIE | (steps << 1);
    S1Arr *a = (S1Arr *)s1_slab_alloc_cls(
        (uint32_t)(sizeof(S1Arr) / 8u), s1_meta_pack(S1_KIND_ARR, aux, s1_arr_init_flatten_cd(len)));
    a->len = len;
    a->u.t.rs = (uintptr_t)root;
    a->u.t.tail = NULL;
    return a;
}

static S1Arr *s1_arr_flat_to_wtrie(const S1Arr *a) {
    int64_t len = a->len;
    const int64_t *data = a->u.f.data;
    size_t nleaves = (size_t)((len + (int64_t)S1_WLEAF_MASK) >> S1_WLEAF_BITS);
    if (nleaves == 0u) abort();
    void *stk[64];
    void **cur = nleaves <= 64u ? stk : (void **)malloc(nleaves * sizeof(void *));
    if (cur == NULL) s1_oom_abort("s1_arr_flat_to_wtrie");
    for (size_t k = 0u; k < nleaves; ++k) {
        int64_t base = (int64_t)(k << S1_WLEAF_BITS);
        int64_t rem = len - base;
        uint32_t used = rem >= (int64_t)S1_WLEAF_N ? S1_WLEAF_N : (uint32_t)rem;
        int64_t *lf = s1_wleaf_alloc(used);
        s1_copy_i64_fast(lf, data + base, (size_t)used);
        if (used < S1_WLEAF_N) memset(lf + used, 0, (size_t)(S1_WLEAF_N - used) * sizeof(int64_t));
        cur[k] = (void *)lf;
    }
    uint32_t steps = 0u;
    size_t count = nleaves;
    while (count > 1u) {
        size_t ncount = (count + (size_t)S1_WINNER_MASK) >> S1_WINNER_BITS;
        for (size_t k = 0u; k < ncount; ++k) {
            int64_t *inn = (int64_t *)s1_slab_alloc_cls(S1_WINNER_N, S1_WINN_META);
            size_t base = k << S1_WINNER_BITS;
            size_t lim = count - base;
            if (lim > S1_WINNER_N) lim = S1_WINNER_N;
            for (size_t j = 0u; j < lim; ++j) inn[j] = (int64_t)(uintptr_t)cur[base + j];
            if (lim < S1_WINNER_N) memset(inn + lim, 0, (S1_WINNER_N - lim) * sizeof(int64_t));
            cur[k] = (void *)inn;
        }
        count = ncount;
        steps += 1u;
    }
    void *root = cur[0];
    if (cur != stk) free(cur);
    return s1_arr_alloc_wtrie(len, steps, root);
}

static S1Arr *s1_arr_flat_to_trie(const S1Arr *a, uint32_t elem_rc) {
    int64_t len = a->len;
    if (elem_rc == 0u && len > 512 && g_s1_bigint_active == 0) {
        return s1_arr_flat_to_wtrie(a);
    }
    const int64_t *data = a->u.f.data;
    if (len <= 0) return (S1Arr *)g_empty_arr_ptr;
    if (len <= 2) {
        int64_t v0 = data[0];
        int64_t v1 = len == 2 ? data[1] : 0;
        s1_dup_elem(v0, elem_rc);
        if (len == 2) s1_dup_elem(v1, elem_rc);
        return s1_arr_alloc_inl(len, v0, v1, elem_rc);
    }
    int64_t toff = s1_tail_off(len);
    int64_t tlen = len - toff;
    S1ArrNode *tail = s1_leaf_alloc(elem_rc);
    for (int64_t j = 0; j < tlen; ++j) {
        int64_t v = data[toff + j];
        s1_dup_elem(v, elem_rc);
        tail->slots[j] = v;
    }
    tail->used = tlen;
    if (toff == 0) {
        return s1_arr_alloc_tree(len, 0, NULL, tail, elem_rc);
    }
    size_t count = (size_t)(toff >> 3);
    if (count == 0u) abort();
    S1ArrNode **cur = (S1ArrNode **)malloc(count * sizeof(S1ArrNode *));
    if (cur == NULL) s1_oom_abort("s1_arr_flat_to_trie");
    for (size_t k = 0u; k < count; ++k) {
        S1ArrNode *lf = s1_leaf_alloc(elem_rc);
        const int64_t *src_w = data + (k << 3);
        for (int j = 0; j < 8; ++j) {
            int64_t v = src_w[j];
            s1_dup_elem(v, elem_rc);
            lf->slots[j] = v;
        }
        lf->used = 8;
        cur[k] = lf;
    }
    int64_t shift = 0;
    while (count > 1u) {
        size_t ncount = (count + 7u) >> 3;
        for (size_t k = 0u; k < ncount; ++k) {
            S1ArrNode *inn = s1_inner_alloc(elem_rc);
            size_t base = k << 3;
            size_t lim = count - base;
            if (lim > 8u) lim = 8u;
            for (size_t j = 0u; j < lim; ++j) {
                inn->slots[j] = (int64_t)(uintptr_t)cur[base + j];
            }
            cur[k] = inn;
        }
        count = ncount;
        shift += 3;
    }
    S1ArrNode *root = cur[0];
    free(cur);
    return s1_arr_alloc_tree(len, shift, root, tail, elem_rc);
}

/* --- 3b. Non-Sticky SHARED_COW Decay, Delayed wtrie Hysteresis, & Amortized Re-Flattening --- */
S1_INLINE uint64_t s1_arr_cow_probation(int64_t len) {
    uint64_t p = (uint64_t)len >> 5;
    if (p < 16u) return 16u;
    if (p > 256u) return 256u;
    return p;
}

S1_INLINE uint64_t s1_arr_cow_strikes(uint64_t meta) {
    return (meta & S1_ARR_META_SHARED_COW) != 0u
        ? ((meta >> S1_ARR_COW_STRIKE_SHIFT) & 0xFULL)
        : 0u;
}

S1_INLINE int s1_arr_cow_should_promote(int64_t len, uint64_t meta, uint32_t elem_rc) {
    if (len <= 512) return 0;
    if ((meta & S1_ARR_META_SHARED_COW) == 0u) return 0;
    uint64_t strikes = s1_arr_cow_strikes(meta);
    uint64_t limit = (elem_rc == 0u && g_s1_bigint_active == 0 && len <= S1_ARR_COW_HYST_MAX_LEN)
        ? (uint64_t)S1_ARR_COW_HYST_STRIKES
        : 1ULL;
    return strikes >= limit;
}

S1_INLINE void s1_arr_cow_record_strike(
    S1RcHdr *src_h,
    S1RcHdr *dst_h,
    int64_t dst_len,
    uint64_t prev_strikes
) {
    uint64_t next_s = prev_strikes < 15u ? (prev_strikes + 1u) : 15u;
    uint64_t prob = s1_arr_cow_probation(dst_len) & S1_ARR_COW_PROB_MASK;
    uint64_t hi = (prob << 16) | (next_s << S1_ARR_COW_STRIKE_SHIFT);
    dst_h->meta = (dst_h->meta & 0xFFFFULL) | S1_ARR_META_SHARED_COW | hi;
    if (src_h->rc != S1_RC_IMMORTAL) {
        src_h->meta = (src_h->meta & 0xFFFFULL) | S1_ARR_META_SHARED_COW | hi;
    }
}

S1_INLINE void s1_arr_decay_shared_cow(S1RcHdr *h) {
    uint64_t meta = h->meta;
    if (__builtin_expect((meta & S1_ARR_META_SHARED_COW) != 0u, 0)) {
        uint64_t prob = (meta >> 16) & S1_ARR_COW_PROB_MASK;
        if (prob > 1u) {
            h->meta = meta - (1ULL << 16);
        } else {
            h->meta = meta & ~(S1_ARR_META_SHARED_COW | ~0xFFFFULL);
        }
    }
}

static void s1_wtrie_copy_to_flat(
    int64_t *dst,
    int64_t len,
    const void *root,
    uint32_t steps
) {
    if (steps == 0u) {
        s1_copy_i64_fast(dst, (const int64_t *)root, (size_t)len);
        return;
    }
    if (steps == 1u) {
        const int64_t *r0 = (const int64_t *)root;
        int64_t off = 0;
        for (uint32_t i = 0u; i < S1_WINNER_N && off < len; ++i) {
            const int64_t *lf = (const int64_t *)(uintptr_t)r0[i];
            int64_t rem = len - off;
            size_t cnt = (rem >= (int64_t)S1_WLEAF_N) ? (size_t)S1_WLEAF_N : (size_t)rem;
            s1_copy_i64_fast(dst + off, lf, cnt);
            off += (int64_t)cnt;
        }
        return;
    }
    if (steps == 2u) {
        const int64_t *r0 = (const int64_t *)root;
        int64_t off = 0;
        for (uint32_t i = 0u; i < S1_WINNER_N && off < len; ++i) {
            const int64_t *r1 = (const int64_t *)(uintptr_t)r0[i];
            for (uint32_t j = 0u; j < S1_WINNER_N && off < len; ++j) {
                const int64_t *lf = (const int64_t *)(uintptr_t)r1[j];
                int64_t rem = len - off;
                size_t cnt = (rem >= (int64_t)S1_WLEAF_N) ? (size_t)S1_WLEAF_N : (size_t)rem;
                s1_copy_i64_fast(dst + off, lf, cnt);
                off += (int64_t)cnt;
            }
        }
        return;
    }
    const int64_t *stk[22];
    uint8_t idx_stk[22];
    uint32_t d = 0u;
    stk[0] = (const int64_t *)root;
    idx_stk[0] = 0u;
    int64_t off = 0;
    while (off < len) {
        uint32_t ci = idx_stk[d];
        if (ci >= S1_WINNER_N) {
            if (d == 0u) break;
            d -= 1u;
            continue;
        }
        idx_stk[d] = (uint8_t)(ci + 1u);
        int64_t cp = stk[d][ci];
        if (cp == 0) {
            if (d == 0u) break;
            d -= 1u;
            continue;
        }
        if (d + 1u == steps) {
            const int64_t *lf = (const int64_t *)(uintptr_t)cp;
            int64_t rem = len - off;
            size_t cnt = (rem >= (int64_t)S1_WLEAF_N) ? (size_t)S1_WLEAF_N : (size_t)rem;
            s1_copy_i64_fast(dst + off, lf, cnt);
            off += (int64_t)cnt;
        } else {
            d += 1u;
            stk[d] = (const int64_t *)(uintptr_t)cp;
            idx_stk[d] = 0u;
        }
    }
}

static void s1_trie8_copy_to_flat(
    int64_t *dst,
    int64_t len,
    const S1ArrNode *root,
    const S1ArrNode *tail,
    uint32_t steps
) {
    int64_t toff = s1_tail_off(len);
    if (toff > 0 && root != NULL) {
        if (steps == 0u) {
            s1_copy_i64_fast(dst, root->slots, (size_t)toff);
        } else {
            const S1ArrNode *stk[22];
            uint8_t idx_stk[22];
            uint32_t d = 0u;
            stk[0] = root;
            idx_stk[0] = 0u;
            int64_t off = 0;
            while (off < toff) {
                uint32_t ci = idx_stk[d];
                if (ci >= 8u) {
                    if (d == 0u) break;
                    d -= 1u;
                    continue;
                }
                idx_stk[d] = (uint8_t)(ci + 1u);
                int64_t cp = stk[d]->slots[ci];
                if (cp == 0) {
                    if (d == 0u) break;
                    d -= 1u;
                    continue;
                }
                if (d + 1u == steps) {
                    const S1ArrNode *lf = (const S1ArrNode *)(uintptr_t)cp;
                    s1_copy_i64_fast(dst + off, lf->slots, 8u);
                    off += 8;
                } else {
                    d += 1u;
                    stk[d] = (const S1ArrNode *)(uintptr_t)cp;
                    idx_stk[d] = 0u;
                }
            }
        }
    }
    int64_t tlen = len - toff;
    if (tlen > 0 && tail != NULL) {
        s1_copy_i64_fast(dst + toff, tail->slots, (size_t)tlen);
    }
}

/* Re-flattens a unique (`rc == 1`) wide-trie or 8-way-trie `S1Arr` in place to a clean `S1_ARR_FLAT`
 * buffer (`SHARED_COW = 0`, `hi48 = 0`), preserving exact `elem_rc` and releasing all old trie nodes. */
static S1_NOINLINE void s1_arr_trie_to_flat_inplace(S1Arr *a) {
    S1RcHdr *h = s1_hdr(a);
    if (__builtin_expect(h->rc != 1u, 0)) return;
    uint64_t meta = h->meta;
    if (__builtin_expect((meta & S1_ARR_META_FLAT) != 0u, 0)) return;
    int64_t len = a->len;
    if (__builtin_expect(len <= 2, 0)) return;
    int64_t cap = s1_arr_next_cap(len);
    int64_t *data = s1_flat_buf_alloc(cap);
    uint32_t steps = (uint32_t)((meta >> 4) & 31u);
    if ((meta & S1_ARR_META_WIDE_TRIE) != 0u) {
        void *old_root = (void *)(a->u.t.rs);
        s1_wtrie_copy_to_flat(data, len, old_root, steps);
        if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
            for (int64_t i = 0; i < len; ++i) s1_int_dup(data[i]);
        }
        a->u.f.cap = cap;
        a->u.f.data = data;
        h->meta = (uint64_t)S1_KIND_ARR | S1_ARR_META_FLAT;
        if (old_root != NULL) {
            if (__builtin_expect(g_s1_slow_flags == 0u, 1)) {
                s1_rc_drop_wtrie_root_nostrict(old_root, meta);
            } else {
                s1_rc_drop((int64_t)(uintptr_t)old_root);
            }
        }
        return;
    }
    uint32_t elem_rc = (uint32_t)((meta >> 3) & 1u);
    S1ArrNode *old_root = (S1ArrNode *)(a->u.t.rs);
    S1ArrNode *old_tail = a->u.t.tail;
    s1_trie8_copy_to_flat(data, len, old_root, old_tail, steps);
    if (elem_rc != 0u) {
        for (int64_t i = 0; i < len; ++i) s1_rc_dup(data[i]);
    } else if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
        for (int64_t i = 0; i < len; ++i) s1_int_dup(data[i]);
    }
    a->u.f.cap = cap;
    a->u.f.data = data;
    h->meta = (uint64_t)S1_KIND_ARR | S1_ARR_META_FLAT | ((uint64_t)elem_rc << 3);
    if (old_root != NULL) s1_rc_drop((int64_t)(uintptr_t)old_root);
    if (old_tail != NULL) s1_rc_drop((int64_t)(uintptr_t)old_tail);
}

S1_INLINE int s1_arr_maybe_flatten_rc1_hdr(
    S1Arr *a,
    S1RcHdr *h,
    uint64_t weight
) {
    uint64_t meta = h->meta;
    uint64_t step = weight << 16;
    if (__builtin_expect(meta >= step + (1ULL << 16), 1)) {
        h->meta = meta - step;
        return 0;
    }
    if (__builtin_expect(meta >= (1ULL << 16), 0)) {
        s1_arr_trie_to_flat_inplace(a);
        return 1;
    }
    return 0;
}

S1_INLINE int s1_arr_maybe_flatten_rc1(S1Arr *a, uint64_t weight) {
    S1RcHdr *h = s1_hdr(a);
    if (__builtin_expect(h->rc != 1u, 0)) return 0;
    return s1_arr_maybe_flatten_rc1_hdr(a, h, weight);
}

static S1ArrNode *s1_new_path(int64_t level, S1ArrNode *leaf, uint32_t elem_rc) {
    S1ArrNode *cur = leaf;
    for (int64_t lv = 3; lv <= level; lv += 3) {
        S1ArrNode *p = s1_inner_alloc(elem_rc);
        p->slots[0] = (int64_t)(uintptr_t)cur;
        cur = p;
    }
    return cur;
}

/* Consumes owned `parent` (or NULL) and owned `leaf`; reuses `parent` in place when rc == 1. */
static S1ArrNode *s1_push_tail_owned(
    int64_t level,
    S1ArrNode *parent,
    int64_t toff,
    S1ArrNode *leaf,
    uint32_t elem_rc
) {
    int64_t sub = (toff >> level) & 7;
    S1ArrNode *ret = NULL;
    int reused = (parent != NULL && s1_is_unique(parent));
    if (reused) {
        ret = parent;
    } else {
        ret = s1_inner_clone_rc(parent, elem_rc);
        if (parent != NULL) s1_rc_drop((int64_t)(uintptr_t)parent);
    }
    if (level == 3) {
        if (ret->slots[sub] != 0) s1_rc_drop(ret->slots[sub]);
        ret->slots[sub] = (int64_t)(uintptr_t)leaf;
    } else {
        S1ArrNode *ch = (S1ArrNode *)(uintptr_t)ret->slots[sub];
        ret->slots[sub] = 0; /* transfer ownership of ch into recursive call */
        ret->slots[sub] = (int64_t)(uintptr_t)(ch ? s1_push_tail_owned(level - 3, ch, toff, leaf, elem_rc)
                                                  : s1_new_path(level - 3, leaf, elem_rc));
    }
    return ret;
}

S1_INLINE S1ArrNode *s1_leaf_for_inline(const S1Arr *a, int64_t idx) {
    int64_t len = a->len;
    if (__builtin_expect(idx >= ((len - 1) & ~7LL), 0)) return a->u.t.tail;
    uint32_t steps = (uint32_t)((s1_chdr(a)->meta >> 4) & 31u);
    S1ArrNode *node = (S1ArrNode *)(a->u.t.rs);
    switch (steps) {
        case 5u:
            node = (S1ArrNode *)(uintptr_t)node->slots[(idx >> 15) & 7];
            /* fall through */
        case 4u:
            node = (S1ArrNode *)(uintptr_t)node->slots[(idx >> 12) & 7];
            /* fall through */
        case 3u:
            node = (S1ArrNode *)(uintptr_t)node->slots[(idx >> 9) & 7];
            /* fall through */
        case 2u:
            node = (S1ArrNode *)(uintptr_t)node->slots[(idx >> 6) & 7];
            /* fall through */
        case 1u:
            node = (S1ArrNode *)(uintptr_t)node->slots[(idx >> 3) & 7];
            /* fall through */
        case 0u:
            break;
        default:
            for (uint32_t lv = steps * 3u; lv > 0u; lv -= 3u) {
                node = (S1ArrNode *)(uintptr_t)node->slots[(idx >> lv) & 7];
            }
            break;
    }
    return node;
}

static S1ArrNode *s1_leaf_for(const S1Arr *a, int64_t idx) {
    if (a->len <= 0) return a->u.t.tail;
    return s1_leaf_for_inline(a, idx);
}

S1_INLINE int64_t s1_wtrie_at_meta(
    const S1Arr *a,
    int64_t idx,
    uint64_t meta
) {
    const int64_t *node = (const int64_t *)(a->u.t.rs);
    uint64_t uidx = (uint64_t)idx;
    uint32_t steps = (uint32_t)((meta >> 4) & 31u);
    if (__builtin_expect(steps == 1u, 1)) {
        node = (const int64_t *)(uintptr_t)node[(uidx >> S1_WLEAF_BITS) & S1_WINNER_MASK];
        return node[uidx & S1_WLEAF_MASK];
    }
    if (__builtin_expect(steps == 2u, 1)) {
        node = (const int64_t *)(uintptr_t)node[(uidx >> (S1_WLEAF_BITS + S1_WINNER_BITS)) & S1_WINNER_MASK];
        node = (const int64_t *)(uintptr_t)node[(uidx >> S1_WLEAF_BITS) & S1_WINNER_MASK];
        return node[uidx & S1_WLEAF_MASK];
    }
    if (__builtin_expect(steps == 3u, 1)) {
        node = (const int64_t *)(uintptr_t)node[(uidx >> (S1_WLEAF_BITS + 2u * S1_WINNER_BITS)) & S1_WINNER_MASK];
        node = (const int64_t *)(uintptr_t)node[(uidx >> (S1_WLEAF_BITS + S1_WINNER_BITS)) & S1_WINNER_MASK];
        node = (const int64_t *)(uintptr_t)node[(uidx >> S1_WLEAF_BITS) & S1_WINNER_MASK];
        return node[uidx & S1_WLEAF_MASK];
    }
    if (steps > 0u) {
        for (uint32_t lv = S1_WLEAF_BITS + (steps - 1u) * S1_WINNER_BITS; ; lv -= S1_WINNER_BITS) {
            node = (const int64_t *)(uintptr_t)node[(uidx >> lv) & S1_WINNER_MASK];
            if (lv == S1_WLEAF_BITS) break;
        }
    }
    return node[uidx & S1_WLEAF_MASK];
}

S1_INLINE int64_t s1_arr_at(const S1Arr *a, int64_t idx) {
    s1_strict_check_kind((int64_t)(uintptr_t)a, S1_KIND_ARR, "s1_arr_at");
    uint64_t meta = s1_chdr(a)->meta;
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        s1_rt_fatal("s1_arr_at", "cannot index packed f32 or unboxed array via generic s1_arr_at");
    }
    if (__builtin_expect((meta & S1_ARR_META_FLAT) != 0u, 1)) {
        return a->u.f.data[idx];
    }
    if ((meta & S1_ARR_META_WIDE_TRIE) != 0u) {
        return s1_wtrie_at_meta(a, idx, meta);
    }
    if (a->len <= 2) return a->u.inl[idx];
    return s1_leaf_for_inline(a, idx)->slots[idx & 7];
}

/* Iterative Perceus path-assoc: consumes owned `node` and owned `val`, reuses unique prefixes in place,
 * and avoids redundant RC dup/drop on replaced child slots when cloning shared nodes. */
static S1ArrNode *s1_do_assoc_owned(
    int64_t level,
    S1ArrNode *node,
    int64_t idx,
    int64_t val,
    uint32_t elem_rc
) {
    uint32_t steps = (uint32_t)(level / 3);
    S1ArrNode *path[21];
    uint8_t subs[21];
    S1ArrNode *cur = node;
    uint32_t lv = (uint32_t)level;
    for (uint32_t d = 0u; d < steps; ++d, lv -= 3u) {
        path[d] = cur;
        uint32_t sub = (uint32_t)((idx >> lv) & 7);
        subs[d] = (uint8_t)sub;
        cur = (S1ArrNode *)(uintptr_t)cur->slots[sub];
    }
    path[steps] = cur;
    uint32_t k = 0u;
    while (k <= steps && s1_is_unique(path[k])) k += 1u;
    uint32_t leaf_slot = (uint32_t)(idx & 7);
    if (k > steps) {
        s1_drop_elem(cur->slots[leaf_slot], elem_rc);
        cur->slots[leaf_slot] = val;
        return node;
    }
    int64_t used = cur->used;
    if (used > 8) used = 8;
    S1ArrNode *nleaf = s1_arrnode_alloc_uninit(S1_KIND_ARR_LEAF, elem_rc);
    memcpy(nleaf->slots, cur->slots, (size_t)used * sizeof(int64_t));
    if (used < 8) memset(nleaf->slots + used, 0, (size_t)(8 - used) * sizeof(int64_t));
    nleaf->used = used;
    if (elem_rc != 0u || g_s1_bigint_active != 0) {
        for (int64_t j = 0; j < used; ++j) {
            if ((uint32_t)j != leaf_slot) s1_dup_elem(nleaf->slots[j], elem_rc);
        }
    }
    nleaf->slots[leaf_slot] = val;
    S1ArrNode *child = nleaf;
    for (int d = (int)steps - 1; d >= (int)k; --d) {
        S1ArrNode *src = path[d];
        uint32_t sub = subs[d];
        S1ArrNode *ni = s1_arrnode_alloc_uninit(S1_KIND_ARR_INNER, elem_rc);
        memcpy(ni->slots, src->slots, sizeof(ni->slots));
        ni->used = 0;
        ni->slots[sub] = 0;
        for (int j = 0; j < 8; ++j) {
            if (ni->slots[j] != 0) s1_rc_dup(ni->slots[j]);
        }
        ni->slots[sub] = (int64_t)(uintptr_t)child;
        child = ni;
    }
    s1_rc_drop((int64_t)(uintptr_t)path[k]);
    if (k == 0u) return child;
    path[k - 1u]->slots[subs[k - 1u]] = (int64_t)(uintptr_t)child;
    return node;
}

/* Consumes owned `node`; reuses in place when rc == 1. Drops the popped leaf slot only if `drop_leaf`. */
static S1ArrNode *s1_pop_tail_owned(int64_t level, S1ArrNode *node, int64_t idx, uint32_t elem_rc) {
    int64_t sub = (idx >> level) & 7;
    S1ArrNode *ret = NULL;
    if (s1_is_unique(node)) {
        ret = node;
    } else {
        ret = s1_inner_clone_rc(node, elem_rc);
        s1_rc_drop((int64_t)(uintptr_t)node);
    }
    if (level > 3) {
        S1ArrNode *ch = (S1ArrNode *)(uintptr_t)ret->slots[sub];
        ret->slots[sub] = 0;
        S1ArrNode *nc = s1_pop_tail_owned(level - 3, ch, idx, elem_rc);
        if (nc == NULL && sub == 0) {
            s1_rc_drop((int64_t)(uintptr_t)ret);
            return NULL;
        }
        ret->slots[sub] = (int64_t)(uintptr_t)nc;
        return ret;
    }
    /* At level == 3, slots[sub] was extracted as the new tail (caller already holds a ref to it). */
    s1_rc_drop(ret->slots[sub]);
    ret->slots[sub] = 0;
    if (sub == 0) {
        s1_rc_drop((int64_t)(uintptr_t)ret);
        return NULL;
    }
    return ret;
}

int64_t s1_arr_empty(void) { return (int64_t)(uintptr_t)g_empty_arr_ptr; }

static S1_NOINLINE int64_t s1_arr_push_flat_grow_swap_farr(
    S1Arr *a,
    int64_t val,
    int64_t elem_rc_i
);

static S1_NOINLINE int64_t s1_wtrie_push_owned(S1Arr *a, int64_t val, uint32_t elem_rc) {
    int64_t len = a->len;
    if (elem_rc != 0u) {
        S1Arr *na = s1_arr_alloc_flat(len + 1, s1_arr_next_cap(len + 1), 1u, 0u);
        uint64_t meta = s1_chdr(a)->meta;
        for (int64_t i = 0; i < len; ++i) {
            int64_t v = s1_wtrie_at_meta(a, i, meta);
            s1_rc_dup(v);
            na->u.f.data[i] = v;
        }
        na->u.f.data[len] = val;
        s1_rc_drop((int64_t)(uintptr_t)a);
        return (int64_t)(uintptr_t)na;
    }
    uint64_t meta = s1_chdr(a)->meta;
    uint32_t steps = (uint32_t)((meta >> 4) & 31u);
    int uniq = s1_is_unique(a);
    uint32_t leaf_slot = (uint32_t)((uint64_t)len & S1_WLEAF_MASK);
    int64_t *path[22];
    uint8_t subs[22];
    if (leaf_slot != 0u) {
        int64_t *cur = (int64_t *)(a->u.t.rs);
        uint32_t lv = S1_WLEAF_BITS + (steps > 0u ? (steps - 1u) * S1_WINNER_BITS : 0u);
        for (uint32_t d = 0u; d < steps; ++d, lv -= S1_WINNER_BITS) {
            path[d] = cur;
            uint32_t sub = (uint32_t)(((uint64_t)len >> lv) & S1_WINNER_MASK);
            subs[d] = (uint8_t)sub;
            cur = (int64_t *)(uintptr_t)cur[sub];
        }
        path[steps] = cur;
        uint32_t k = 0u;
        if (uniq) {
            while (k <= steps && s1_is_unique(path[k])) k += 1u;
            if (k > steps) {
                cur[leaf_slot] = val;
                s1_hdr(cur)->meta = s1_meta_pack(S1_KIND_ARR_LEAF, S1_ARR_AUX_WIDE_TRIE, (uint64_t)(leaf_slot + 1u));
                a->len = len + 1;
                return (int64_t)(uintptr_t)a;
            }
        }
        int64_t *nleaf = s1_wleaf_alloc(leaf_slot + 1u);
        s1_copy_i64_fast(nleaf, cur, (size_t)leaf_slot);
        nleaf[leaf_slot] = val;
        if (g_s1_bigint_active != 0) {
            for (uint32_t j = 0u; j < leaf_slot; ++j) s1_int_dup(nleaf[j]);
        }
        void *child = (void *)nleaf;
        for (int d = (int)steps - 1; d >= (int)k; --d) {
            const int64_t *src = path[d];
            uint32_t sub = subs[d];
            int64_t *ni = (int64_t *)s1_slab_alloc_cls(S1_WINNER_N, S1_WINN_META);
            memcpy(ni, src, S1_WINNER_N * sizeof(int64_t));
            for (uint32_t j = 0u; j < S1_WINNER_N; ++j) {
                int64_t w = ni[j];
                if (w == 0) break;
                if (j != sub) s1_rc_dup(w);
            }
            ni[sub] = (int64_t)(uintptr_t)child;
            child = (void *)ni;
        }
        if (uniq) {
            s1_rc_drop((int64_t)(uintptr_t)path[k]);
            if (k == 0u) a->u.t.rs = (uintptr_t)child;
            else path[k - 1u][subs[k - 1u]] = (int64_t)(uintptr_t)child;
            a->len = len + 1;
            return (int64_t)(uintptr_t)a;
        }
        s1_rc_drop((int64_t)(uintptr_t)a);
        return (int64_t)(uintptr_t)s1_arr_alloc_wtrie(len + 1, steps, child);
    }
    int64_t *nleaf = s1_wleaf_alloc(1u);
    nleaf[0] = val;
    uint32_t total_bits = S1_WLEAF_BITS + steps * S1_WINNER_BITS;
    if (total_bits < 62u && (uint64_t)len == ((uint64_t)1u << total_bits)) {
        void *child = (void *)nleaf;
        for (uint32_t d = 0u; d < steps; ++d) {
            int64_t *inn = (int64_t *)s1_slab_alloc_cls(S1_WINNER_N, S1_WINN_META);
            memset(inn, 0, S1_WINNER_N * sizeof(int64_t));
            inn[0] = (int64_t)(uintptr_t)child;
            child = (void *)inn;
        }
        int64_t *nroot = (int64_t *)s1_slab_alloc_cls(S1_WINNER_N, S1_WINN_META);
        memset(nroot, 0, S1_WINNER_N * sizeof(int64_t));
        void *old_root = (void *)(a->u.t.rs);
        if (!uniq) s1_rc_dup((int64_t)(uintptr_t)old_root);
        nroot[0] = (int64_t)(uintptr_t)old_root;
        nroot[1] = (int64_t)(uintptr_t)child;
        uint32_t nsteps = steps + 1u;
        if (uniq) {
            a->len = len + 1;
            a->u.t.rs = (uintptr_t)nroot;
            s1_hdr(a)->meta = s1_meta_pack(S1_KIND_ARR, S1_ARR_AUX_WIDE_TRIE | (nsteps << 1), s1_hdr_hi48(s1_hdr(a)));
            return (int64_t)(uintptr_t)a;
        }
        s1_rc_drop((int64_t)(uintptr_t)a);
        return (int64_t)(uintptr_t)s1_arr_alloc_wtrie(len + 1, nsteps, (void *)nroot);
    }
    int64_t *cur = (int64_t *)(a->u.t.rs);
    uint32_t lv = S1_WLEAF_BITS + (steps - 1u) * S1_WINNER_BITS;
    uint32_t stop_d = 0u;
    for (uint32_t d = 0u; d < steps; ++d, lv -= S1_WINNER_BITS) {
        path[d] = cur;
        uint32_t sub = (uint32_t)(((uint64_t)len >> lv) & S1_WINNER_MASK);
        subs[d] = (uint8_t)sub;
        stop_d = d;
        if (cur[sub] == 0) break;
        cur = (int64_t *)(uintptr_t)cur[sub];
    }
    void *child = (void *)nleaf;
    for (uint32_t d = stop_d + 1u; d < steps; ++d) {
        int64_t *inn = (int64_t *)s1_slab_alloc_cls(S1_WINNER_N, S1_WINN_META);
        memset(inn, 0, S1_WINNER_N * sizeof(int64_t));
        inn[0] = (int64_t)(uintptr_t)child;
        child = (void *)inn;
    }
    uint32_t k = 0u;
    if (uniq) {
        while (k <= stop_d && s1_is_unique(path[k])) k += 1u;
        if (k > stop_d) {
            path[stop_d][subs[stop_d]] = (int64_t)(uintptr_t)child;
            a->len = len + 1;
            return (int64_t)(uintptr_t)a;
        }
    }
    for (int d = (int)stop_d; d >= (int)k; --d) {
        const int64_t *src = path[d];
        uint32_t sub = subs[d];
        int64_t *ni = (int64_t *)s1_slab_alloc_cls(S1_WINNER_N, S1_WINN_META);
        s1_copy_i64_fast(ni, src, S1_WINNER_N);
        for (uint32_t j = 0u; j < S1_WINNER_N; ++j) {
            if (j != sub && ni[j] != 0) s1_rc_dup(ni[j]);
        }
        ni[sub] = (int64_t)(uintptr_t)child;
        child = (void *)ni;
    }
    if (uniq) {
        s1_rc_drop((int64_t)(uintptr_t)path[k]);
        if (k == 0u) a->u.t.rs = (uintptr_t)child;
        else path[k - 1u][subs[k - 1u]] = (int64_t)(uintptr_t)child;
        a->len = len + 1;
        return (int64_t)(uintptr_t)a;
    }
    s1_rc_drop((int64_t)(uintptr_t)a);
    return (int64_t)(uintptr_t)s1_arr_alloc_wtrie(len + 1, steps, child);
}

static S1_NOINLINE int64_t s1_arr_push_rc_slow(int64_t a_ptr, int64_t val, int64_t elem_rc_i) {
    uint32_t elem_rc = (uint32_t)(elem_rc_i != 0 ? 1u : 0u);
    if (__builtin_expect(a_ptr == 0, 0)) a_ptr = s1_arr_empty();
    S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
    s1_strict_check_kind(a_ptr, S1_KIND_ARR, "s1_arr_push_rc");
    S1RcHdr *h = s1_hdr(a);
    uint64_t meta = h->meta;
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        s1_rt_fatal("s1_arr_push_rc", "cannot push onto packed f32 or unboxed array via generic s1_arr_push_rc");
    }
    int64_t len = a->len;
    int uniq = (h->rc == 1u);
    if (__builtin_expect(uniq && (meta & S1_ARR_META_FLAT) != 0u, 1)) {
    flat_uniq:
        if (__builtin_expect(len > 0, 1)) {
            if (elem_rc != 0u && (meta & 8u) == 0u) {
                meta |= 8u;
                h->meta = meta;
            }
            if (__builtin_expect((meta & S1_ARR_META_SHARED_COW) != 0u, 0)) {
                s1_arr_decay_shared_cow(h);
            }
            if (__builtin_expect(len < a->u.f.cap, 1)) {
                a->u.f.data[len] = val;
                a->len = len + 1;
                return a_ptr;
            }
        } else if (a->u.f.cap > 0) {
            h->meta = s1_meta_pack(S1_KIND_ARR, S1_ARR_AUX_FLAT | elem_rc, 0u);
            a->u.f.data[0] = val;
            a->len = 1;
            return a_ptr;
        } else {
            h->meta = s1_meta_pack(S1_KIND_ARR, S1_ARR_AUX_FLAT | elem_rc, 0u);
        }
        int64_t old_cap = a->u.f.cap;
        int64_t new_cap = old_cap > 0 ? old_cap * 2 : 8;
        if (__builtin_expect(new_cap <= len, 0)) new_cap = s1_arr_next_cap(len + 1);
        if (__builtin_expect((uint64_t)new_cap > SIZE_MAX / sizeof(int64_t), 0)) s1_oom_abort("s1_arr_push_rc_slow");
        if (((uint64_t)old_cap - 4u) <= (4096u - 4u) && s1_buf_slab_cap_ok(new_cap) && new_cap > len) {
            uint64_t fbi = s1_buf_slab_bi_unchecked(new_cap);
            if (g_s1_farr_hot[fbi] != NULL || g_s1_farr_slab[fbi].head != NULL) {
                return s1_arr_push_flat_grow_swap_farr(a, val, (int64_t)elem_rc);
            }
        }
        int64_t *nd = NULL;
        if (__builtin_expect(s1_buf_slab_cap_ok(new_cap), 1)) {
            uint64_t nbi = s1_buf_slab_bi_unchecked(new_cap);
            nd = (int64_t *)s1_buf_cache_pop(&g_s1_buf_hot[nbi], &g_s1_buf_slab[nbi]);
        }
        if (__builtin_expect(nd != NULL, 1)) {
            if (len > 0 && a->u.f.data != NULL) s1_copy_i64_fast(nd, a->u.f.data, (size_t)len);
            s1_flat_buf_free(a->u.f.data, old_cap);
        } else {
            nd = (int64_t *)realloc(a->u.f.data, (size_t)new_cap * sizeof(int64_t));
            if (nd == NULL) s1_oom_abort("s1_arr_push_flat_grow");
            g_s1_alloc_bytes += (int64_t)((size_t)(new_cap - old_cap) * sizeof(int64_t));
        }
        a->u.f.data = nd;
        a->u.f.cap = new_cap;
        nd[len] = val;
        a->len = len + 1;
        return a_ptr;
    }
    if (len == 0) {
        s1_rc_drop(a_ptr);
        S1Arr *na = s1_arr_alloc_flat(1, 8, elem_rc, 0u);
        na->u.f.data[0] = val;
        return (int64_t)(uintptr_t)na;
    }
    if (elem_rc == 0u) elem_rc = (uint32_t)((meta >> 3) & 1u);
    if (__builtin_expect((meta & S1_ARR_META_FLAT) == 0u, 0) && uniq && len > 2) {
        if (s1_arr_maybe_flatten_rc1_hdr(a, h, S1_ARR_FLATTEN_WRITE_W)) {
            meta = h->meta;
            goto flat_uniq;
        }
    }
    if (__builtin_expect((meta & S1_ARR_META_FLAT) != 0u, 1)) {
        if (s1_arr_cow_should_promote(len, meta, elem_rc)) {
            S1Arr *tr = s1_arr_flat_to_trie(a, elem_rc);
            s1_rc_drop(a_ptr);
            a_ptr = (int64_t)(uintptr_t)tr;
            a = tr;
            uniq = 1;
        } else {
            int64_t new_cap = s1_arr_next_cap(len + 1);
            uint32_t extra = (len > 512) ? S1_ARR_AUX_SHARED_COW : 0u;
            uint64_t prev_s = s1_arr_cow_strikes(meta);
            S1Arr *na = s1_arr_alloc_flat(len + 1, new_cap, elem_rc, extra);
            if (extra != 0u) s1_arr_cow_record_strike(h, s1_hdr(na), len + 1, prev_s);
            s1_copy_i64_fast(na->u.f.data, a->u.f.data, (size_t)len);
            if (__builtin_expect(elem_rc != 0u, 0)) {
                for (int64_t i = 0; i < len; ++i) s1_rc_dup(na->u.f.data[i]);
            } else if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
                for (int64_t i = 0; i < len; ++i) s1_int_dup(na->u.f.data[i]);
            }
            na->u.f.data[len] = val;
            if (__builtin_expect(g_s1_rt_strict_nz == 0u, 1)) {
                if (__builtin_expect(h->rc != S1_RC_IMMORTAL, 1)) h->rc -= 1u;
            } else {
                s1_rc_drop(a_ptr);
            }
            return (int64_t)(uintptr_t)na;
        }
    }
    if ((s1_chdr(a)->meta & S1_ARR_META_WIDE_TRIE) != 0u) {
        return s1_wtrie_push_owned(a, val, elem_rc);
    }
    if (len == 1) {
        if (uniq) {
            a->len = 2; a->u.inl[1] = val;
            return a_ptr;
        }
        int64_t v0 = a->u.inl[0];
        s1_dup_elem(v0, elem_rc);
        s1_rc_drop(a_ptr);
        return (int64_t)(uintptr_t)s1_arr_alloc_inl(2, v0, val, elem_rc);
    }
    if (len == 2) {
        S1ArrNode *nt = s1_leaf_alloc(elem_rc);
        nt->slots[0] = a->u.inl[0]; nt->slots[1] = a->u.inl[1]; nt->slots[2] = val; nt->used = 3;
        if (uniq) {
            a->len = 3; s1_arr_set_rs(a, NULL, 0); a->u.t.tail = nt;
            return a_ptr;
        }
        s1_dup_elem(nt->slots[0], elem_rc);
        s1_dup_elem(nt->slots[1], elem_rc);
        s1_rc_drop(a_ptr);
        return (int64_t)(uintptr_t)s1_arr_alloc_tree(3, 0, NULL, nt, elem_rc);
    }
    int64_t toff = s1_tail_off(len);
    S1ArrNode *root = s1_arr_root(a);
    int64_t shift = s1_arr_shift(a);
    S1ArrNode *old_tail = a->u.t.tail;
    if (len - toff < 8) {
        int64_t slot = len - toff;
        S1ArrNode *nt = NULL;
        if (uniq && s1_is_unique(old_tail) && old_tail->used == slot) {
            nt = old_tail;
            nt->slots[slot] = val;
            nt->used = slot + 1;
            a->len = len + 1;
            return a_ptr;
        }
        nt = s1_leaf_clone_rc(old_tail, slot, elem_rc);
        nt->slots[slot] = val;
        nt->used = slot + 1;
        if (uniq) {
            s1_rc_drop((int64_t)(uintptr_t)old_tail);
            a->len = len + 1; a->u.t.tail = nt;
            return a_ptr;
        }
        if (root != NULL) s1_rc_dup((int64_t)(uintptr_t)root);
        s1_rc_drop(a_ptr);
        return (int64_t)(uintptr_t)s1_arr_alloc_tree(len + 1, shift, root, nt, elem_rc);
    }
    S1ArrNode *nt = s1_leaf_alloc(elem_rc);
    nt->slots[0] = val; nt->used = 1;
    S1ArrNode *moved_tail = old_tail;
    S1ArrNode *moved_root = root;
    if (!uniq) {
        s1_rc_dup((int64_t)(uintptr_t)moved_tail);
        if (moved_root != NULL) s1_rc_dup((int64_t)(uintptr_t)moved_root);
        s1_rc_drop(a_ptr);
    } else {
        a->u.t.rs = 0; a->u.t.tail = NULL;
    }
    if (moved_root == NULL) {
        if (uniq) {
            a->len = len + 1; s1_arr_set_rs(a, moved_tail, 0); a->u.t.tail = nt;
            return a_ptr;
        }
        return (int64_t)(uintptr_t)s1_arr_alloc_tree(len + 1, 0, moved_tail, nt, elem_rc);
    }
    int64_t nshift = shift;
    S1ArrNode *nroot;
    if ((toff >> 3) >= ((int64_t)1 << nshift)) {
        nroot = s1_inner_alloc(elem_rc);
        nroot->slots[0] = (int64_t)(uintptr_t)moved_root;
        nroot->slots[1] = (int64_t)(uintptr_t)s1_new_path(nshift, moved_tail, elem_rc);
        nshift += 3;
    } else {
        nroot = s1_push_tail_owned(nshift, moved_root, toff, moved_tail, elem_rc);
    }
    if (uniq) {
        a->len = len + 1; s1_arr_set_rs(a, nroot, nshift); a->u.t.tail = nt;
        return a_ptr;
    }
    return (int64_t)(uintptr_t)s1_arr_alloc_tree(len + 1, nshift, nroot, nt, elem_rc);
}

static S1_NOINLINE int64_t s1_arr_push_flat_grow_realloc_slow(
    S1Arr *a,
    int64_t val,
    int64_t elem_rc_i
) {
    if (elem_rc_i != 0) s1_hdr(a)->meta |= 8u;
    int64_t len = a->len;
    int64_t old_cap = a->u.f.cap;
    int64_t new_cap = old_cap > 0 ? (old_cap <= 256 ? old_cap * 4 : old_cap * 2) : 8;
    if (new_cap <= len) new_cap = s1_arr_next_cap(len + 1);
    if ((uint64_t)new_cap > SIZE_MAX / sizeof(int64_t)) s1_oom_abort("s1_arr_push_flat_grow_realloc_slow");
    int64_t *nd = (int64_t *)realloc(a->u.f.data, (size_t)new_cap * sizeof(int64_t));
    if (nd == NULL) s1_oom_abort("s1_arr_push_flat_grow_realloc_slow");
    g_s1_alloc_bytes += (int64_t)((size_t)(new_cap - old_cap) * sizeof(int64_t));
    a->u.f.data = nd;
    a->u.f.cap = new_cap;
    nd[len] = val;
    a->len = len + 1;
    return (int64_t)(uintptr_t)a;
}

static S1_NOINLINE int64_t s1_arr_push_flat_grow_free_old_slow(
    S1Arr *a,
    int64_t *old_data
) {
    free(old_data);
    return (int64_t)(uintptr_t)a;
}

static S1_NOINLINE int64_t s1_arr_push_flat_grow_swap_farr(
    S1Arr *a,
    int64_t val,
    int64_t elem_rc_i
) {
    int64_t old_cap = a->u.f.cap;
    int64_t new_cap = old_cap * 2;
    int64_t len = a->len;
    if (__builtin_expect(
            ((uint64_t)old_cap - 4u) > (4096u - 4u) || new_cap <= len,
            0)) {
        return s1_arr_push_flat_grow_realloc_slow(a, val, elem_rc_i);
    }
    uint64_t obi = s1_buf_slab_bi_unchecked(old_cap);
    uint64_t nbi = obi + 1u;
    S1Arr *fa = (S1Arr *)s1_cache_pop(&g_s1_farr_hot[nbi], &g_s1_farr_slab[nbi]);
    if (__builtin_expect(fa == NULL, 0)) {
        return s1_arr_push_flat_grow_realloc_slow(a, val, elem_rc_i);
    }
    if (__builtin_expect(g_s1_rt_strict_nz != 0u, 0) && g_s1_rt_strict == 1) {
        s1_strict_audit_farr_pop(fa, new_cap);
    }
    if (__builtin_expect(elem_rc_i != 0, 0)) s1_hdr(a)->meta |= 8u;
    int64_t *nd = fa->u.f.data;
    int64_t *old_data = a->u.f.data;
    int64_t *dst_end = nd + len;
    if (__builtin_expect(old_data != NULL, 1)) {
        dst_end = s1_copy_i64_fast_end(nd, old_data, (size_t)len);
    }
    *dst_end = val;
    a->u.f.data = nd;
    a->u.f.cap = new_cap;
    a->len = len + 1;
    if (__builtin_expect(old_data != NULL, 1)) {
        fa->u.f.data = old_data;
        fa->u.f.cap = old_cap;
        if (__builtin_expect(g_s1_rt_strict_nz != 0u, 0) && g_s1_rt_strict == 1) {
            if (!s1_try_free_farr_any(fa, s1_hdr(fa))) {
                s1_flat_buf_free(old_data, old_cap);
                fa->u.f.data = NULL;
                fa->u.f.cap = 0;
                s1_rc_free_node_cls(fa, (uint32_t)(sizeof(S1Arr) / 8u));
            }
            return (int64_t)(uintptr_t)a;
        }
        if (__builtin_expect(s1_cache_push(&g_s1_farr_hot[obi], &g_s1_farr_slab[obi], (void *)fa), 1)) {
            return (int64_t)(uintptr_t)a;
        }
        s1_flat_buf_free(old_data, old_cap);
        fa->u.f.data = NULL;
        fa->u.f.cap = 0;
        s1_rc_free_node_cls(fa, (uint32_t)(sizeof(S1Arr) / 8u));
        return (int64_t)(uintptr_t)a;
    }
    fa->u.f.data = NULL;
    fa->u.f.cap = 0;
    s1_rc_free_node_cls(fa, (uint32_t)(sizeof(S1Arr) / 8u));
    return (int64_t)(uintptr_t)a;
}

static S1_NOINLINE int64_t s1_arr_push_flat_grow_fast(
    S1Arr *a,
    int64_t val,
    int64_t elem_rc_i
) {
    int64_t old_cap = a->u.f.cap;
    int64_t new_cap = old_cap <= 256 ? old_cap * 4 : old_cap * 2;
    int64_t len = a->len;
    if (__builtin_expect(
            ((uint64_t)old_cap - 4u) > (4096u - 4u) || new_cap <= len,
            0)) {
        return s1_arr_push_flat_grow_realloc_slow(a, val, elem_rc_i);
    }
    uint64_t obi = s1_buf_slab_bi_unchecked(old_cap);
    uint64_t nbi = obi + (old_cap <= 256 ? 2u : 1u);
    S1Arr *fa = (S1Arr *)s1_cache_pop(&g_s1_farr_hot[nbi], &g_s1_farr_slab[nbi]);
    if (__builtin_expect(fa != NULL, 1)) {
        if (__builtin_expect(elem_rc_i != 0, 0)) s1_hdr(a)->meta |= 8u;
        int64_t *nd = fa->u.f.data;
        int64_t *old_data = a->u.f.data;
        int64_t *dst_end = nd + len;
        if (__builtin_expect(old_data != NULL, 1)) {
            dst_end = s1_copy_i64_fast_end(nd, old_data, (size_t)len);
        }
        *dst_end = val;
        a->u.f.data = nd;
        a->u.f.cap = new_cap;
#if S1_X86_64_GNU_ASM
        __asm__("addq $1, %0" : "+m"(a->len) : : "cc");
#else
        a->len = len + 1;
#endif
        if (__builtin_expect(old_data != NULL, 1)) {
            fa->u.f.data = old_data;
            fa->u.f.cap = old_cap;
            if (__builtin_expect(s1_cache_push(&g_s1_farr_hot[obi], &g_s1_farr_slab[obi], (void *)fa), 1)) {
                return (int64_t)(uintptr_t)a;
            }
            s1_flat_buf_free(old_data, old_cap);
            fa->u.f.data = NULL;
            fa->u.f.cap = 0;
            s1_rc_free_node_cls(fa, (uint32_t)(sizeof(S1Arr) / 8u));
            return (int64_t)(uintptr_t)a;
        }
        fa->u.f.data = NULL;
        fa->u.f.cap = 0;
        s1_rc_free_node_cls(fa, (uint32_t)(sizeof(S1Arr) / 8u));
        return (int64_t)(uintptr_t)a;
    }
    int64_t *nd = (int64_t *)s1_buf_cache_pop(&g_s1_buf_hot[nbi], &g_s1_buf_slab[nbi]);
    if (__builtin_expect(nd == NULL, 0)) {
        return s1_arr_push_flat_grow_realloc_slow(a, val, elem_rc_i);
    }
    if (__builtin_expect(elem_rc_i != 0, 0)) s1_hdr(a)->meta |= 8u;
    int64_t *old_data = a->u.f.data;
    int64_t *dst_end = nd + len;
    if (__builtin_expect(old_data != NULL, 1)) {
        dst_end = s1_copy_i64_fast_end(nd, old_data, (size_t)len);
    }
    *dst_end = val;
    a->u.f.data = nd;
    a->u.f.cap = new_cap;
#if S1_X86_64_GNU_ASM
    __asm__("addq $1, %0" : "+m"(a->len) : : "cc");
#else
    a->len = len + 1;
#endif
    if (__builtin_expect(old_data != NULL, 1)) {
        if (__builtin_expect(s1_buf_cache_push(&g_s1_buf_hot[obi], &g_s1_buf_slab[obi], (void *)old_data), 1)) {
            return (int64_t)(uintptr_t)a;
        }
        return s1_arr_push_flat_grow_free_old_slow(a, old_data);
    }
    return (int64_t)(uintptr_t)a;
}

#if defined(__GNUC__) && !defined(__clang__)
#define S1_NOINLINE_NOCLONE __attribute__((noinline, noclone))
#else
#define S1_NOINLINE_NOCLONE S1_NOINLINE
#endif
/* Matches s1_arr_push_rc's 3-arg SysV ABI so s1_arr_push_rc never shuffles %rsi/%rdx on entry. */
static S1_NOINLINE_NOCLONE int64_t s1_arr_push_empty_fast(
    int64_t empty_ptr,
    int64_t val,
    int64_t elem_rc_i
) {
    /* C8: Initial push onto g_empty_arr_ptr: allocate cap=8 (raw bi=3) from pre-paired farr cache first. */
    const uint64_t init_bi = 3u; /* cap = 8 */
    S1Arr *na = (S1Arr *)s1_cache_pop(&g_s1_farr_hot[init_bi], &g_s1_farr_slab[init_bi]);
    if (__builtin_expect(na == NULL, 0)) {
        return s1_arr_push_rc_slow(empty_ptr, val, elem_rc_i);
    }
    if (__builtin_expect(elem_rc_i != 0, 0)) {
        s1_hdr(na)->meta = (uint64_t)S1_KIND_ARR | S1_ARR_META_FLAT | 8ULL;
    }
    na->len = 1;
    na->u.f.data[0] = val;
    return (int64_t)(uintptr_t)na;
}

static S1_NOINLINE int64_t s1_arr_push_rc_nonscalar(
    int64_t a_ptr,
    int64_t val,
    int64_t elem_rc_i
) {
    S1Arr *fa = (S1Arr *)(uintptr_t)a_ptr;
    S1RcHdr *fh = s1_hdr(fa);
    uint64_t meta = fh->meta;
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        s1_rt_fatal("s1_arr_push_rc", "cannot push onto packed f32 or unboxed array via generic s1_arr_push_rc");
    }
    if (__builtin_expect((meta & S1_ARR_META_FLAT) != 0u, 1)) {
        if (elem_rc_i != 0 && (meta & 8u) == 0u) fh->meta = meta | 8u;
        s1_arr_decay_shared_cow(fh);
        int64_t flen = fa->len;
        if (__builtin_expect(flen < fa->u.f.cap, 1)) {
            fa->u.f.data[flen] = val;
            fa->len = flen + 1;
            return a_ptr;
        }
        return s1_arr_push_flat_grow_fast(fa, val, elem_rc_i);
    }
    return s1_arr_push_rc_slow(a_ptr, val, elem_rc_i);
}

/* Perceus `rc == 1` in-place array push (frameless fast path + lean grow + noinline cold fallback).
 * Ownership: `a_ptr` OWNED, `val` OWNED; returns OWNED updated array. */
int64_t s1_arr_push_rc(int64_t a_ptr, int64_t val, int64_t elem_rc_i) {
    if (__builtin_expect(a_ptr > g_s1_strict_ptr_floor, 1)) {
        S1Arr *fa = (S1Arr *)(uintptr_t)a_ptr;
        S1RcHdr *fh = s1_hdr(fa);
        if (__builtin_expect(fh->rc == 1u, 1)) {
            if (__builtin_expect(
                    fh->meta == ((uint64_t)(S1_KIND_ARR | S1_ARR_META_FLAT) + ((uint64_t)elem_rc_i << 3)),
                    1)) {
                int64_t flen = fa->len;
                if (__builtin_expect(flen < fa->u.f.cap, 1)) {
                    fa->u.f.data[flen] = val;
#if S1_X86_64_GNU_ASM
                    __asm__("addq $1, %0" : "+m"(fa->len) : : "cc");
#else
                    fa->len = flen + 1;
#endif
                    return a_ptr;
                }
                return s1_arr_push_flat_grow_fast(fa, val, elem_rc_i);
            }
            return s1_arr_push_rc_nonscalar(a_ptr, val, elem_rc_i);
        }
        if (fa == g_empty_arr_ptr) {
            return s1_arr_push_empty_fast(a_ptr, val, elem_rc_i);
        }
    }
    return s1_arr_push_rc_slow(a_ptr, val, elem_rc_i);
}

int64_t zed_s1_arr_push(int64_t a_ptr, int64_t val) {
    uint32_t erc = (a_ptr != 0) ? s1_arr_elem_rc((const S1Arr *)(uintptr_t)a_ptr) : 0u;
    return s1_arr_push_rc(a_ptr, val, (int64_t)erc);
}

static S1_NOINLINE int64_t s1_arr_from_words_rc_slow(int64_t buf_ptr, int64_t len, int64_t elem_rc) {
    if (len <= 0) { s1_rc_drop(buf_ptr); return s1_arr_empty(); }
    const int64_t *ws = (const int64_t *)(uintptr_t)buf_ptr;
    S1Arr *na = s1_arr_alloc_flat(len, s1_arr_next_cap(len), elem_rc != 0 ? 1u : 0u, 0u);
    s1_copy_i64_fast(na->u.f.data, ws, (size_t)len);
    s1_rc_drop(buf_ptr);
    return (int64_t)(uintptr_t)na;
}

static S1_NOINLINE int64_t s1_arr_from_words_drop_buf_slow(int64_t na_ptr, int64_t buf_ptr) {
    s1_rc_drop(buf_ptr);
    return na_ptr;
}

int64_t s1_arr_from_words_rc(int64_t buf_ptr, int64_t len, int64_t elem_rc) {
    if (__builtin_expect(
            buf_ptr > g_s1_fast_ptr_floor && (uint64_t)(len - 1) < S1_BUF_SLAB_MAX_CAP,
            1)) {
        uint64_t bi = len <= 4 ? 2u : (uint64_t)(64 - __builtin_clzll((uint64_t)(len - 1)));
        S1Arr *na = (S1Arr *)s1_cache_pop(&g_s1_farr_hot[bi], &g_s1_farr_slab[bi]);
        if (__builtin_expect(na == NULL, 0)) {
            return s1_arr_from_words_rc_slow(buf_ptr, len, elem_rc);
        }
        if (__builtin_expect(elem_rc != 0, 0)) {
            s1_hdr(na)->meta = (uint64_t)S1_KIND_ARR | S1_ARR_META_FLAT | 8ULL;
        }
        na->len = len;
        const int64_t *ws = (const int64_t *)(uintptr_t)buf_ptr;
        s1_copy_i64_fast(na->u.f.data, ws, (size_t)len);
        S1RcHdr *bh = s1_hdr((void *)(uintptr_t)buf_ptr);
        if (__builtin_expect(bh->rc == 1u, 1)) {
            uint64_t bm = bh->meta;
            if (__builtin_expect((bm & 0x7FFFu) == S1_KIND_STR, 1)) {
                uint32_t scls = (uint32_t)(bm >> 16);
                if (__builtin_expect((scls - 2u) < (S1_NODE_SLAB_CLASSES - 2u), 1)
                    && __builtin_expect(s1_node_cache_push_norm(scls, (void *)(uintptr_t)buf_ptr, 0), 1)) {
                    return (int64_t)(uintptr_t)na;
                }
            }
        }
        return s1_arr_from_words_drop_buf_slow((int64_t)(uintptr_t)na, buf_ptr);
    }
    return s1_arr_from_words_rc_slow(buf_ptr, len, elem_rc);
}

int64_t s1_arr_from_words(int64_t buf_ptr, int64_t len) {
    return s1_arr_from_words_rc(buf_ptr, len, 0);
}

static S1_NOINLINE int64_t s1_arr_get_unchecked_slow(int64_t a_ptr, int64_t idx) {
    S1Arr *a = a_ptr != 0 ? (S1Arr *)(uintptr_t)a_ptr : (S1Arr *)g_empty_arr_ptr;
    s1_strict_check_kind((int64_t)(uintptr_t)a, S1_KIND_ARR, "s1_arr_get_unchecked");
    uint64_t meta = s1_chdr(a)->meta;
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        s1_rt_fatal("s1_arr_get_unchecked", "cannot index packed f32 or unboxed array via generic get");
    }
    if ((meta & S1_ARR_META_FLAT) != 0u) {
        if (s1_hdr(a)->rc == 1u) s1_arr_decay_shared_cow(s1_hdr(a));
    } else if (a->len > 2 && s1_arr_maybe_flatten_rc1(a, S1_ARR_FLATTEN_READ_W)) {
        meta = s1_chdr(a)->meta;
    }
    int64_t v = (meta & S1_ARR_META_FLAT) != 0u
        ? a->u.f.data[idx]
        : ((meta & S1_ARR_META_WIDE_TRIE) != 0u
            ? s1_wtrie_at_meta(a, idx, meta)
            : (a->len <= 2 ? a->u.inl[idx] : s1_leaf_for(a, idx)->slots[idx & 7]));
    if ((meta & 8u) != 0u) s1_rc_dup(v);
    else if (g_s1_bigint_active != 0) s1_int_dup(v);
    return v;
}

static S1_NOINLINE int64_t s1_arr_get_unchecked_flatten_tail(
    S1Arr *a,
    int64_t idx,
    uint64_t meta
) {
    s1_arr_trie_to_flat_inplace(a);
    int64_t v = a->u.f.data[idx];
    if (__builtin_expect((meta & 8u) != 0u, 0) && __builtin_expect(v != 0, 1)) {
        S1RcHdr *vh = s1_hdr((void *)(uintptr_t)v);
        if (__builtin_expect(vh->rc != S1_RC_IMMORTAL, 1)) vh->rc += 1u;
    }
    return v;
}

static S1_NOINLINE int64_t s1_arr_get_unchecked_other(int64_t a_ptr, int64_t idx) {
    S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
    uint64_t meta = s1_chdr(a)->meta;
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        s1_rt_fatal("s1_arr_get_unchecked", "cannot index packed f32 or unboxed array via generic get");
    }
    if (__builtin_expect((meta & S1_ARR_META_WIDE_TRIE) != 0u, 1)) {
        if (__builtin_expect(meta >= (2ULL << 16), 1)) {
            if (__builtin_expect(s1_hdr(a)->rc == 1u, 1)) {
                s1_hdr(a)->meta = meta - (1ULL << 16);
            }
        } else if (__builtin_expect(meta >= (1ULL << 16) && s1_hdr(a)->rc == 1u, 0)) {
            return s1_arr_get_unchecked_flatten_tail(a, idx, meta);
        }
        return s1_wtrie_at_meta(a, idx, meta);
    }
    int64_t v;
    if (__builtin_expect((meta & S1_ARR_META_FLAT) != 0u, 1)) {
        if (s1_hdr(a)->rc == 1u) s1_arr_decay_shared_cow(s1_hdr(a));
        v = a->u.f.data[idx];
    } else if (__builtin_expect(a->len > 2, 1)) {
        if (__builtin_expect(meta >= (1ULL << 16), 1) && __builtin_expect(s1_hdr(a)->rc == 1u, 1)) {
            if (__builtin_expect(meta >= (2ULL << 16), 1)) {
                s1_hdr(a)->meta = meta - (1ULL << 16);
            } else {
                return s1_arr_get_unchecked_flatten_tail(a, idx, meta);
            }
        }
        v = s1_leaf_for_inline(a, idx)->slots[idx & 7];
    } else {
        v = a->u.inl[idx];
    }
    if (__builtin_expect((meta & 8u) != 0u, 0) && __builtin_expect(v != 0, 1)) {
        S1RcHdr *vh = s1_hdr((void *)(uintptr_t)v);
#if S1_X86_64_GNU_ASM
        __asm__ goto(
            "cmpq $-1, %0\n\t"
            "je %l[gunc_imm]\n\t"
            "addq $1, %0"
            :
            : "m"(vh->rc)
            : "cc", "memory"
            : gunc_imm
        );
    gunc_imm:;
#else
        if (__builtin_expect(vh->rc != S1_RC_IMMORTAL, 1)) vh->rc += 1u;
#endif
    }
    return v;
}

int64_t s1_arr_get_unchecked(int64_t a_ptr, int64_t idx) {
    if (__builtin_expect(a_ptr > g_s1_fast_ptr_floor, 1)) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
        if (__builtin_expect(s1_chdr(a)->meta == (S1_KIND_ARR | S1_ARR_META_FLAT), 1)) {
            return a->u.f.data[idx];
        }
        return s1_arr_get_unchecked_other(a_ptr, idx);
    }
    return s1_arr_get_unchecked_slow(a_ptr, idx);
}

static S1_NOINLINE int64_t s1_arr_get_unchecked_borrowed_slow(int64_t a_ptr, int64_t idx) {
    S1Arr *a = a_ptr != 0 ? (S1Arr *)(uintptr_t)a_ptr : (S1Arr *)g_empty_arr_ptr;
    s1_strict_check_kind((int64_t)(uintptr_t)a, S1_KIND_ARR, "s1_arr_get_unchecked_borrowed");
    uint64_t meta = s1_chdr(a)->meta;
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        s1_rt_fatal(
            "s1_arr_get_unchecked_borrowed",
            "cannot index packed f32 or unboxed array via generic get"
        );
    }
    if ((meta & S1_ARR_META_FLAT) != 0u) {
        if (s1_hdr(a)->rc == 1u) s1_arr_decay_shared_cow(s1_hdr(a));
    } else if (a->len > 2 && s1_arr_maybe_flatten_rc1(a, S1_ARR_FLATTEN_READ_W)) {
        meta = s1_chdr(a)->meta;
    }
    return (meta & S1_ARR_META_FLAT) != 0u
        ? a->u.f.data[idx]
        : ((meta & S1_ARR_META_WIDE_TRIE) != 0u
            ? s1_wtrie_at_meta(a, idx, meta)
            : (a->len <= 2 ? a->u.inl[idx] : s1_leaf_for(a, idx)->slots[idx & 7]));
}

int64_t s1_arr_get_unchecked_borrowed(int64_t a_ptr, int64_t idx) {
    if (__builtin_expect(a_ptr > g_s1_fast_ptr_floor, 1)) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
        if (__builtin_expect((s1_chdr(a)->meta & ~(uint64_t)8u) == (S1_KIND_ARR | S1_ARR_META_FLAT), 1)) {
            return a->u.f.data[idx];
        }
    }
    return s1_arr_get_unchecked_borrowed_slow(a_ptr, idx);
}

static S1_NOINLINE S1Word s1_arr_get_checked_slow(int64_t a_ptr, int64_t idx, int64_t oob_tag) {
    S1Arr *a = a_ptr != 0 ? (S1Arr *)(uintptr_t)a_ptr : (S1Arr *)g_empty_arr_ptr;
    s1_strict_check_kind((int64_t)(uintptr_t)a, S1_KIND_ARR, "s1_arr_get_checked");
    if (__builtin_expect((uint64_t)idx >= (uint64_t)a->len, 0)) {
        S1Word w = {oob_tag, 0};
        return w;
    }
    uint64_t meta = s1_chdr(a)->meta;
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        S1Word w = {oob_tag, 0};
        return w;
    }
    if ((meta & S1_ARR_META_FLAT) != 0u) {
        if (s1_hdr(a)->rc == 1u) s1_arr_decay_shared_cow(s1_hdr(a));
    } else if (a->len > 2 && s1_arr_maybe_flatten_rc1(a, S1_ARR_FLATTEN_READ_W)) {
        meta = s1_chdr(a)->meta;
    }
    int64_t v = (meta & S1_ARR_META_FLAT) != 0u
        ? a->u.f.data[idx]
        : ((meta & S1_ARR_META_WIDE_TRIE) != 0u
            ? s1_wtrie_at_meta(a, idx, meta)
            : (a->len <= 2 ? a->u.inl[idx] : s1_leaf_for(a, idx)->slots[idx & 7]));
    if ((meta & 8u) != 0u) s1_rc_dup(v);
    else if (g_s1_bigint_active != 0) s1_int_dup(v);
    S1Word w = {0, v};
    return w;
}

static S1_NOINLINE S1Word s1_arr_get_checked_flatten_tail(
    S1Arr *a,
    int64_t idx,
    uint64_t meta
) {
    s1_arr_trie_to_flat_inplace(a);
    int64_t v = a->u.f.data[idx];
    if (__builtin_expect((meta & 8u) != 0u, 0) && __builtin_expect(v != 0, 1)) {
        S1RcHdr *vh = s1_hdr((void *)(uintptr_t)v);
        if (__builtin_expect(vh->rc != S1_RC_IMMORTAL, 1)) vh->rc += 1u;
    }
    S1Word w = {0, v};
    return w;
}

static S1_NOINLINE S1Word s1_arr_get_checked_other(S1Arr *a, int64_t idx, uint64_t meta) {
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        s1_rt_fatal("s1_arr_get_checked", "cannot index packed f32 or unboxed array via generic get");
    }
    if (__builtin_expect((meta & S1_ARR_META_WIDE_TRIE) != 0u, 1)) {
        if (__builtin_expect(meta >= (2ULL << 16), 1)) {
            if (__builtin_expect(s1_hdr(a)->rc == 1u, 1)) {
                s1_hdr(a)->meta = meta - (1ULL << 16);
            }
        } else if (__builtin_expect(meta >= (1ULL << 16) && s1_hdr(a)->rc == 1u, 0)) {
            return s1_arr_get_checked_flatten_tail(a, idx, meta);
        }
        S1Word w = {0, s1_wtrie_at_meta(a, idx, meta)};
        return w;
    }
    int64_t v;
    if (__builtin_expect((meta & S1_ARR_META_FLAT) != 0u, 0)) {
        if (s1_hdr(a)->rc == 1u) s1_arr_decay_shared_cow(s1_hdr(a));
        v = a->u.f.data[idx];
    } else if (__builtin_expect(a->len > 2, 1)) {
        if (__builtin_expect(meta >= (1ULL << 16), 1) && __builtin_expect(s1_hdr(a)->rc == 1u, 1)) {
            if (__builtin_expect(meta >= (2ULL << 16), 1)) {
                s1_hdr(a)->meta = meta - (1ULL << 16);
            } else {
                return s1_arr_get_checked_flatten_tail(a, idx, meta);
            }
        }
        v = s1_leaf_for_inline(a, idx)->slots[idx & 7];
    } else {
        v = a->u.inl[idx];
    }
    if (__builtin_expect((meta & 8u) != 0u, 0) && __builtin_expect(v != 0, 1)) {
        S1RcHdr *vh = s1_hdr((void *)(uintptr_t)v);
#if S1_X86_64_GNU_ASM
        __asm__ goto(
            "cmpq $-1, %0\n\t"
            "je %l[goth_imm]\n\t"
            "addq $1, %0"
            :
            : "m"(vh->rc)
            : "cc", "memory"
            : goth_imm
        );
    goth_imm:;
#else
        if (__builtin_expect(vh->rc != S1_RC_IMMORTAL, 1)) vh->rc += 1u;
#endif
    }
    S1Word w = {0, v};
    return w;
}

S1Word s1_arr_get_checked(int64_t a_ptr, int64_t idx, int64_t oob_tag) {
    if (__builtin_expect(a_ptr > g_s1_fast_ptr_floor, 1)) {
        S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
        if (__builtin_expect((uint64_t)idx < (uint64_t)a->len, 1)) {
            uint64_t meta = s1_chdr(a)->meta;
            if (__builtin_expect(meta == (S1_KIND_ARR | S1_ARR_META_FLAT), 1)) {
                S1Word w = {0, a->u.f.data[idx]};
                return w;
            }
            if (__builtin_expect(meta == (S1_KIND_ARR | S1_ARR_META_FLAT | 8u), 1)) {
                int64_t v = a->u.f.data[idx];
                if (__builtin_expect(v != 0, 1)) {
                    S1RcHdr *vh = s1_hdr((void *)(uintptr_t)v);
#if S1_X86_64_GNU_ASM
                    __asm__ goto(
                        "cmpq $-1, %0\n\t"
                        "je %l[gchk_imm]\n\t"
                        "addq $1, %0"
                        :
                        : "m"(vh->rc)
                        : "cc", "memory"
                        : gchk_imm
                    );
                gchk_imm:;
#else
                    if (__builtin_expect(vh->rc != S1_RC_IMMORTAL, 1)) vh->rc += 1u;
#endif
                }
                S1Word w = {0, v};
                return w;
            }
            return s1_arr_get_checked_other(a, idx, meta);
        }
    }
    return s1_arr_get_checked_slow(a_ptr, idx, oob_tag);
}

static S1_NOINLINE S1Word s1_arr_get_checked_borrowed_slow(
    int64_t a_ptr,
    int64_t idx,
    int64_t oob_tag
) {
    S1Arr *a = a_ptr != 0 ? (S1Arr *)(uintptr_t)a_ptr : (S1Arr *)g_empty_arr_ptr;
    s1_strict_check_kind((int64_t)(uintptr_t)a, S1_KIND_ARR, "s1_arr_get_checked_borrowed");
    if (__builtin_expect((uint64_t)idx >= (uint64_t)a->len, 0)) {
        S1Word w = {oob_tag, 0};
        return w;
    }
    uint64_t meta = s1_chdr(a)->meta;
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        S1Word w = {oob_tag, 0};
        return w;
    }
    if ((meta & S1_ARR_META_FLAT) != 0u) {
        if (s1_hdr(a)->rc == 1u) s1_arr_decay_shared_cow(s1_hdr(a));
    } else if (a->len > 2 && s1_arr_maybe_flatten_rc1(a, S1_ARR_FLATTEN_READ_W)) {
        meta = s1_chdr(a)->meta;
    }
    int64_t v = (meta & S1_ARR_META_FLAT) != 0u
        ? a->u.f.data[idx]
        : ((meta & S1_ARR_META_WIDE_TRIE) != 0u
            ? s1_wtrie_at_meta(a, idx, meta)
            : (a->len <= 2 ? a->u.inl[idx] : s1_leaf_for(a, idx)->slots[idx & 7]));
    S1Word w = {0, v};
    return w;
}

S1Word s1_arr_get_checked_borrowed(int64_t a_ptr, int64_t idx, int64_t oob_tag) {
    if (__builtin_expect(a_ptr > g_s1_fast_ptr_floor, 1)) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
        if (__builtin_expect((uint64_t)idx < (uint64_t)a->len, 1)) {
            if (__builtin_expect(
                (s1_chdr(a)->meta & ~(uint64_t)8u) == (S1_KIND_ARR | S1_ARR_META_FLAT),
                1
            )) {
                S1Word w = {0, a->u.f.data[idx]};
                return w;
            }
        }
    }
    return s1_arr_get_checked_borrowed_slow(a_ptr, idx, oob_tag);
}

static S1_NOINLINE S1Word s1_wtrie_set_slow(S1Arr *a, int64_t idx, int64_t val) {
    uint64_t meta = s1_chdr(a)->meta;
    uint32_t steps = (uint32_t)((meta >> 4) & 31u);
    uint64_t uidx = (uint64_t)idx;
    uint32_t leaf_slot = (uint32_t)(uidx & S1_WLEAF_MASK);
    int uniq = s1_is_unique(a);
    int64_t *path[22];
    uint8_t subs[22];
    int64_t *cur = (int64_t *)(a->u.t.rs);
    if (__builtin_expect(steps == 1u, 1)) {
        uint32_t s0 = (uint32_t)((uidx >> S1_WLEAF_BITS) & S1_WINNER_MASK);
        path[0] = cur;
        subs[0] = (uint8_t)s0;
        cur = (int64_t *)(uintptr_t)cur[s0];
    } else if (__builtin_expect(steps == 2u, 1)) {
        uint32_t s0 = (uint32_t)((uidx >> (S1_WLEAF_BITS + S1_WINNER_BITS)) & S1_WINNER_MASK);
        path[0] = cur;
        subs[0] = (uint8_t)s0;
        cur = (int64_t *)(uintptr_t)cur[s0];
        uint32_t s1 = (uint32_t)((uidx >> S1_WLEAF_BITS) & S1_WINNER_MASK);
        path[1] = cur;
        subs[1] = (uint8_t)s1;
        cur = (int64_t *)(uintptr_t)cur[s1];
    } else if (steps > 0u) {
        uint32_t lv = S1_WLEAF_BITS + (steps - 1u) * S1_WINNER_BITS;
        for (uint32_t d = 0u; d < steps; ++d, lv -= S1_WINNER_BITS) {
            path[d] = cur;
            uint32_t sub = (uint32_t)((uidx >> lv) & S1_WINNER_MASK);
            subs[d] = (uint8_t)sub;
            cur = (int64_t *)(uintptr_t)cur[sub];
        }
    }
    if (cur[leaf_slot] == val) {
        if (g_s1_bigint_active != 0) s1_int_drop(val);
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    path[steps] = cur;
    uint32_t k = 0u;
    if (uniq) {
        while (k <= steps && s1_is_unique(path[k])) k += 1u;
        if (k > steps) {
            if (g_s1_bigint_active != 0) s1_int_drop(cur[leaf_slot]);
            cur[leaf_slot] = val;
            S1Word w = {0, (int64_t)(uintptr_t)a};
            return w;
        }
    }
    uint32_t used = (uint32_t)s1_hdr_hi48(s1_chdr(cur));
    if (used > S1_WLEAF_N) used = S1_WLEAF_N;
    int64_t *nleaf = s1_wleaf_alloc(used);
    s1_copy_i64_fast(nleaf, cur, (size_t)used);
    if (g_s1_bigint_active != 0) {
        for (uint32_t j = 0u; j < used; ++j) {
            if (j != leaf_slot) s1_int_dup(nleaf[j]);
        }
    }
    nleaf[leaf_slot] = val;
    void *child = (void *)nleaf;
    for (int d = (int)steps - 1; d >= (int)k; --d) {
        const int64_t *src = path[d];
        uint32_t sub = subs[d];
        int64_t *ni = (int64_t *)s1_slab_alloc_cls(S1_WINNER_N, S1_WINN_META);
        memcpy(ni, src, S1_WINNER_N * sizeof(int64_t));
        for (uint32_t j = 0u; j < S1_WINNER_N; ++j) {
            int64_t w = ni[j];
            if (w == 0) break;
            if (j != sub) s1_rc_dup(w);
        }
        ni[sub] = (int64_t)(uintptr_t)child;
        child = (void *)ni;
    }
    if (uniq) {
        s1_rc_drop((int64_t)(uintptr_t)path[k]);
        if (k == 0u) a->u.t.rs = (uintptr_t)child;
        else path[k - 1u][subs[k - 1u]] = (int64_t)(uintptr_t)child;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    int64_t len = a->len;
    s1_rc_drop((int64_t)(uintptr_t)a);
    S1Word w = {0, (int64_t)(uintptr_t)s1_arr_alloc_wtrie(len, steps, child)};
    return w;
}

/* Perceus `rc == 1` in-place array set.
 * Ownership: `a_ptr` OWNED, `val` OWNED; returns OWNED updated array or OOB. */
static S1_NOINLINE S1Word s1_arr_set_checked_rc_slow(
    int64_t a_ptr,
    int64_t idx,
    int64_t val,
    int64_t oob_tag,
    int64_t elem_rc_i
) {
    if (a_ptr == 0) a_ptr = s1_arr_empty();
    S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
    s1_strict_check_kind(a_ptr, S1_KIND_ARR, "s1_arr_set_checked_rc");
    uint64_t meta = s1_chdr(a)->meta;
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        s1_rt_fatal("s1_arr_set_checked_rc", "cannot mutate packed f32 or unboxed array via generic set");
    }
    uint32_t elem_rc = (elem_rc_i != 0 || ((meta & 8u) != 0u)) ? 1u : 0u;
    if (__builtin_expect((uint64_t)idx >= (uint64_t)a->len, 0)) {
        s1_rc_drop(a_ptr);
        s1_drop_elem(val, elem_rc);
        S1Word w = {oob_tag, 0};
        return w;
    }
    if (__builtin_expect((meta & S1_ARR_META_FLAT) == 0u, 0) && a->len > 2) {
        if (s1_arr_maybe_flatten_rc1(a, S1_ARR_FLATTEN_WRITE_W)) {
            meta = s1_chdr(a)->meta;
        }
    }
    if (__builtin_expect((meta & S1_ARR_META_FLAT) != 0u, 1)) {
        int64_t old = a->u.f.data[idx];
        if (old == val) {
            if (s1_is_unique(a)) s1_arr_decay_shared_cow(s1_hdr(a));
            s1_drop_elem(val, elem_rc);
            S1Word w = {0, a_ptr};
            return w;
        }
        if (__builtin_expect(s1_is_unique(a), 1)) {
            if (elem_rc != 0u) s1_hdr(a)->meta |= 8u;
            s1_arr_decay_shared_cow(s1_hdr(a));
            a->u.f.data[idx] = val;
            if (__builtin_expect(elem_rc != 0u, 0)) s1_rc_drop(old);
            else if (__builtin_expect(g_s1_bigint_active != 0, 0)) s1_int_drop(old);
            S1Word w = {0, a_ptr};
            return w;
        }
        int64_t len = a->len;
        if (s1_arr_cow_should_promote(len, meta, elem_rc)) {
            S1Arr *tr = s1_arr_flat_to_trie(a, elem_rc);
            s1_rc_drop(a_ptr);
            a_ptr = (int64_t)(uintptr_t)tr;
            a = tr;
            meta = s1_chdr(a)->meta;
        } else {
            int64_t cap = a->u.f.cap >= len ? a->u.f.cap : s1_arr_next_cap(len);
            uint32_t extra = (len > 512) ? S1_ARR_AUX_SHARED_COW : 0u;
            uint64_t prev_s = s1_arr_cow_strikes(meta);
            S1RcHdr *ah = s1_hdr(a);
            S1Arr *na = s1_arr_alloc_flat(len, cap, elem_rc, extra);
            if (extra != 0u) s1_arr_cow_record_strike(ah, s1_hdr(na), len, prev_s);
            s1_copy_i64_fast(na->u.f.data, a->u.f.data, (size_t)len);
            if (__builtin_expect(elem_rc != 0u, 0)) {
                for (int64_t i = 0; i < len; ++i) {
                    if (i != idx) s1_rc_dup(na->u.f.data[i]);
                }
            } else if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
                for (int64_t i = 0; i < len; ++i) {
                    if (i != idx) s1_int_dup(na->u.f.data[i]);
                }
            }
            na->u.f.data[idx] = val;
            if (__builtin_expect(g_s1_rt_strict_nz == 0u, 1)) {
                if (__builtin_expect(ah->rc != S1_RC_IMMORTAL, 1)) ah->rc -= 1u;
            } else {
                s1_rc_drop(a_ptr);
            }
            S1Word w = {0, (int64_t)(uintptr_t)na};
            return w;
        }
    } else if ((meta & S1_ARR_META_WIDE_TRIE) != 0u) {
        return s1_wtrie_set_slow(a, idx, val);
    } else if (s1_arr_at(a, idx) == val) {
        s1_drop_elem(val, elem_rc);
        S1Word w = {0, a_ptr};
        return w;
    }
    if ((meta & S1_ARR_META_WIDE_TRIE) != 0u) {
        return s1_wtrie_set_slow(a, idx, val);
    }
    int uniq = s1_is_unique(a);
    if (a->len <= 2) {
        if (uniq) {
            s1_drop_elem(a->u.inl[idx], elem_rc);
            a->u.inl[idx] = val;
            S1Word w = {0, a_ptr};
            return w;
        }
        int64_t v0 = idx == 0 ? val : a->u.inl[0];
        int64_t v1 = idx == 1 ? val : a->u.inl[1];
        if (idx != 0 && a->len >= 1) s1_dup_elem(v0, elem_rc);
        if (idx != 1 && a->len >= 2) s1_dup_elem(v1, elem_rc);
        s1_rc_drop(a_ptr);
        S1Word w = {0, (int64_t)(uintptr_t)s1_arr_alloc_inl(a->len, v0, v1, elem_rc)};
        return w;
    }
    S1ArrNode *root = s1_arr_root(a);
    int64_t shift = s1_arr_shift(a);
    int64_t toff = s1_tail_off(a->len);
    if (idx >= toff) {
        S1ArrNode *old_tail = a->u.t.tail;
        if (uniq && s1_is_unique(old_tail)) {
            s1_drop_elem(old_tail->slots[idx & 7], elem_rc);
            old_tail->slots[idx & 7] = val;
            S1Word w = {0, a_ptr};
            return w;
        }
        int64_t tlen = a->len - toff;
        if (tlen > 8) tlen = 8;
        int64_t tslot = idx & 7;
        S1ArrNode *nt = s1_arrnode_alloc_uninit(S1_KIND_ARR_LEAF, elem_rc);
        if (old_tail != NULL) {
            memcpy(nt->slots, old_tail->slots, (size_t)tlen * sizeof(int64_t));
            if (tlen < 8) memset(nt->slots + tlen, 0, (size_t)(8 - tlen) * sizeof(int64_t));
            nt->used = tlen;
            if (elem_rc != 0u || g_s1_bigint_active != 0) {
                for (int64_t j = 0; j < tlen; ++j) {
                    if (j != tslot) s1_dup_elem(nt->slots[j], elem_rc);
                }
            }
        } else {
            memset(nt, 0, sizeof(S1ArrNode));
            nt->used = tlen;
        }
        nt->slots[tslot] = val;
        if (uniq) {
            s1_rc_drop((int64_t)(uintptr_t)old_tail);
            a->u.t.tail = nt;
            S1Word w = {0, a_ptr};
            return w;
        }
        if (root != NULL) s1_rc_dup((int64_t)(uintptr_t)root);
        s1_rc_drop(a_ptr);
        S1Word w = {0, (int64_t)(uintptr_t)s1_arr_alloc_tree(a->len, shift, root, nt, elem_rc)};
        return w;
    }
    S1ArrNode *moved_root = root;
    S1ArrNode *old_tail = a->u.t.tail;
    int64_t len = a->len;
    if (!uniq) {
        s1_rc_dup((int64_t)(uintptr_t)moved_root);
        s1_rc_dup((int64_t)(uintptr_t)old_tail);
        s1_rc_drop(a_ptr);
    } else {
        a->u.t.rs = 0;
    }
    S1ArrNode *nr = s1_do_assoc_owned(shift, moved_root, idx, val, elem_rc);
    if (uniq) {
        s1_arr_set_rs(a, nr, shift);
        S1Word w = {0, a_ptr};
        return w;
    }
    S1Word w = {0, (int64_t)(uintptr_t)s1_arr_alloc_tree(len, shift, nr, old_tail, elem_rc)};
    return w;
}

static S1_NOINLINE S1Word s1_arr_set_cow_flat_scalar_alloc_slow(
    int64_t a_ptr,
    int64_t idx,
    int64_t val,
    int64_t cap
) {
    S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
    int64_t len = a->len;
    S1RcHdr *ah = s1_hdr(a);
    if (__builtin_expect((int64_t)ah->rc > 0, 1)) ah->rc -= 1u;
    else if (ah->rc != S1_RC_IMMORTAL) ah->rc -= 1u;
    S1Arr *na = s1_arr_alloc_flat_slow(len, cap, 0u, 0u);
    s1_copy_i64_fast(na->u.f.data, a->u.f.data, (size_t)len);
    na->u.f.data[idx] = val;
    S1Word w = {0, (int64_t)(uintptr_t)na};
    return w;
}

static S1_NOINLINE S1Word s1_arr_set_cow_flat_scalar(
    int64_t a_ptr,
    int64_t idx,
    int64_t val,
    int64_t oob_tag
) {
    S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
    int64_t *src_data = a->u.f.data;
    if (__builtin_expect(src_data[idx] == val, 0)) {
        S1Word w = {0, a_ptr};
        return w;
    }
    int64_t len = a->len;
    if (__builtin_expect(len > 512, 0)) {
        return s1_arr_set_checked_rc_slow(a_ptr, idx, val, oob_tag, 0);
    }
    int64_t cap = a->u.f.cap;
    if (__builtin_expect(!s1_buf_slab_cap_ok(cap), 0)) {
        return s1_arr_set_cow_flat_scalar_alloc_slow(a_ptr, idx, val, cap < len ? s1_arr_next_cap(len) : cap);
    }
    uint64_t bi = s1_buf_slab_bi_unchecked(cap);
    S1Arr *na = (S1Arr *)s1_cache_pop(&g_s1_farr_hot[bi], &g_s1_farr_slab[bi]);
    if (__builtin_expect(na == NULL, 0)) {
        return s1_arr_set_cow_flat_scalar_alloc_slow(a_ptr, idx, val, cap);
    }
    S1RcHdr *ah = s1_hdr(a);
#if S1_X86_64_GNU_ASM
    __asm__ goto(
        "cmpq $-1, %0\n\t"
        "je %l[cow_imm]\n\t"
        "subq $1, %0"
        :
        : "m"(ah->rc)
        : "cc", "memory"
        : cow_imm
    );
cow_imm:;
#else
    if (__builtin_expect(ah->rc != S1_RC_IMMORTAL, 1)) ah->rc -= 1u;
#endif
    int64_t *data = na->u.f.data;
    na->len = len;
    s1_copy_i64_fast(data, src_data, (size_t)len);
    data[idx] = val;
    S1Word w = {0, (int64_t)(uintptr_t)na};
    return w;
}

static S1_NOINLINE S1Word s1_arr_set_drop_old_rc(int64_t a_ptr, int64_t old) {
    s1_rc_drop_zero_fast((void *)(uintptr_t)old);
    S1Word w = {0, a_ptr};
    return w;
}

S1_INLINE int64_t *s1_winner_slab_pop(void) {
    void *p = s1_slab_pop(&g_s1_node_slab[S1_WINNER_N]);
    if (__builtin_expect(p != NULL, 1)) {
        s1_hdr(p)->meta = S1_WINN_META;
        return (int64_t *)p;
    }
    p = g_s1_node_hot[S1_WINNER_N];
    if (__builtin_expect(p != NULL, 1)) {
        g_s1_node_hot[S1_WINNER_N] = NULL;
        s1_hdr(p)->meta = S1_WINN_META;
        return (int64_t *)p;
    }
    return (int64_t *)s1_rc_alloc_raw_slow(S1_WINNER_N * sizeof(int64_t), S1_WINN_META);
}

S1_INLINE int64_t *s1_wleaf_alloc_nostrict(uint64_t leaf_meta) {
    void *p = s1_cache_pop(&g_s1_wleaf_hot, &g_s1_wleaf_slab);
    if (__builtin_expect(p != NULL, 1)) {
        s1_hdr(p)->meta = leaf_meta;
        return (int64_t *)p;
    }
    return (int64_t *)s1_rc_alloc_raw_slow(S1_WLEAF_N * sizeof(int64_t), leaf_meta);
}

S1_INLINE void s1_wleaf_copy_fast(int64_t *dst, const int64_t *src) {
    memcpy(dst, src, S1_WLEAF_N * sizeof(int64_t));
}

S1_INLINE void s1_wleaf_copy_active(int64_t *dst, const int64_t *src, uint64_t leaf_meta) {
    uint32_t used = (uint32_t)(leaf_meta >> 16);
    if (__builtin_expect(used >= S1_WLEAF_N, 1)) {
        s1_wleaf_copy_fast(dst, src);
    } else {
        s1_copy_i64_fast(dst, src, (size_t)used);
    }
}

S1_INLINE int64_t *s1_winner_clone_nostrict(
    const int64_t *src_s,
    uint32_t sub,
    void *new_child
) {
    int64_t *dst_s = s1_winner_slab_pop();
    memcpy(dst_s, src_s, S1_WINNER_N * sizeof(int64_t));
    int64_t wlast = src_s[S1_WINNER_N - 1u];
    if (__builtin_expect(wlast != 0, 1)) {
        for (uint32_t j = 0u; j < S1_WINNER_N; ++j) {
            if (j != sub) s1_hdr((void *)(uintptr_t)src_s[j])->rc += 1u;
        }
    } else {
        for (uint32_t j = 0u; j < S1_WINNER_N - 1u; ++j) {
            int64_t w = src_s[j];
            if (w == 0) break;
            if (j != sub) s1_hdr((void *)(uintptr_t)w)->rc += 1u;
        }
    }
    dst_s[sub] = (int64_t)(uintptr_t)new_child;
    return dst_s;
}

static S1_NOINLINE S1Word s1_arr_set_trie_flatten_tail(
    S1Arr *a,
    int64_t idx,
    int64_t val
) {
    s1_arr_trie_to_flat_inplace(a);
    a->u.f.data[idx] = val;
    S1Word w = {0, (int64_t)(uintptr_t)a};
    return w;
}

/* Compact frameless fast path for steps == 1 wide scalar trie set (`513..4096` with L=512, B=8). */
static S1_NOINLINE S1Word s1_arr_set_wtrie_s1(S1Arr *a, int64_t idx, int64_t val) {
    S1RcHdr *h = s1_hdr(a);
    uint64_t uidx = (uint64_t)idx;
    int64_t *r0 = (int64_t *)(a->u.t.rs);
    uint32_t s0 = (uint32_t)((uidx >> S1_WLEAF_BITS) & S1_WINNER_MASK);
    int64_t *leaf = (int64_t *)(uintptr_t)r0[s0];
    uint32_t ls = (uint32_t)(uidx & S1_WLEAF_MASK);
    if (__builtin_expect(leaf[ls] == val, 0)) {
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    int uniq = (h->rc == 1u);
    if (uniq) {
        uint64_t hm = h->meta;
        if (__builtin_expect(hm >= ((S1_ARR_FLATTEN_WRITE_W + 1ULL) << 16), 1)) {
            h->meta = hm - (S1_ARR_FLATTEN_WRITE_W << 16);
        } else if (__builtin_expect(hm >= (1ULL << 16), 0)) {
            return s1_arr_set_trie_flatten_tail(a, idx, val);
        }
        if (s1_hdr(r0)->rc == 1u && s1_hdr(leaf)->rc == 1u) {
            leaf[ls] = val;
            S1Word w = {0, (int64_t)(uintptr_t)a};
            return w;
        }
    }
    uint64_t lmeta = s1_chdr(leaf)->meta;
    int64_t *nleaf = s1_wleaf_alloc_nostrict(lmeta);
    s1_wleaf_copy_active(nleaf, leaf, lmeta);
    nleaf[ls] = val;
    if (uniq && s1_hdr(r0)->rc == 1u) {
        s1_hdr(leaf)->rc -= 1u;
        r0[s0] = (int64_t)(uintptr_t)nleaf;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    int64_t *nr0 = s1_winner_clone_nostrict(r0, s0, nleaf);
    if (uniq) {
        s1_hdr(r0)->rc -= 1u;
        a->u.t.rs = (uintptr_t)nr0;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    if (__builtin_expect(h->rc != S1_RC_IMMORTAL, 1)) h->rc -= 1u;
    S1Arr *na = (S1Arr *)s1_slab_alloc_cls(
        3u, (S1_KIND_ARR | S1_ARR_META_WIDE_TRIE | (1ULL << 4)) | (144ULL << 16));
    na->len = a->len;
    na->u.t.rs = (uintptr_t)nr0;
    na->u.t.tail = NULL;
    S1Word w = {0, (int64_t)(uintptr_t)na};
    return w;
}

/* Compact frameless fast path for steps == 2 wide scalar trie set (`4097..32768` with L=512, B=8). */
static S1_NOINLINE S1Word s1_arr_set_wtrie_s2(S1Arr *a, int64_t idx, int64_t val) {
    S1RcHdr *h = s1_hdr(a);
    uint64_t uidx = (uint64_t)idx;
    int64_t *r0 = (int64_t *)(a->u.t.rs);
    uint32_t s0 = (uint32_t)((uidx >> (S1_WLEAF_BITS + S1_WINNER_BITS)) & S1_WINNER_MASK);
    int64_t *r1 = (int64_t *)(uintptr_t)r0[s0];
    uint32_t s1 = (uint32_t)((uidx >> S1_WLEAF_BITS) & S1_WINNER_MASK);
    int64_t *leaf = (int64_t *)(uintptr_t)r1[s1];
    uint32_t ls = (uint32_t)(uidx & S1_WLEAF_MASK);
    if (__builtin_expect(leaf[ls] == val, 0)) {
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    int uniq = (h->rc == 1u);
    int r0u = 0;
    if (uniq) {
        uint64_t hm = h->meta;
        if (__builtin_expect(hm >= ((S1_ARR_FLATTEN_WRITE_W + 1ULL) << 16), 1)) {
            h->meta = hm - (S1_ARR_FLATTEN_WRITE_W << 16);
        } else if (__builtin_expect(hm >= (1ULL << 16), 0)) {
            return s1_arr_set_trie_flatten_tail(a, idx, val);
        }
        r0u = (s1_hdr(r0)->rc == 1u);
        if (r0u && s1_hdr(r1)->rc == 1u && s1_hdr(leaf)->rc == 1u) {
            leaf[ls] = val;
            S1Word w = {0, (int64_t)(uintptr_t)a};
            return w;
        }
    }
    uint64_t lmeta = s1_chdr(leaf)->meta;
    int64_t *nleaf = s1_wleaf_alloc_nostrict(lmeta);
    s1_wleaf_copy_active(nleaf, leaf, lmeta);
    nleaf[ls] = val;
    if (r0u && s1_hdr(r1)->rc == 1u) {
        s1_hdr(leaf)->rc -= 1u;
        r1[s1] = (int64_t)(uintptr_t)nleaf;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    int64_t *nr1 = s1_winner_clone_nostrict(r1, s1, nleaf);
    if (r0u) {
        s1_hdr(r1)->rc -= 1u;
        r0[s0] = (int64_t)(uintptr_t)nr1;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    int64_t *nr0 = s1_winner_clone_nostrict(r0, s0, nr1);
    if (uniq) {
        s1_hdr(r0)->rc -= 1u;
        a->u.t.rs = (uintptr_t)nr0;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    if (__builtin_expect(h->rc != S1_RC_IMMORTAL, 1)) h->rc -= 1u;
    int64_t len = a->len;
    S1Arr *na = (S1Arr *)s1_slab_alloc_cls(
        3u, (S1_KIND_ARR | S1_ARR_META_WIDE_TRIE | (2ULL << 4)) | (s1_arr_init_flatten_cd(len) << 16));
    na->len = len;
    na->u.t.rs = (uintptr_t)nr0;
    na->u.t.tail = NULL;
    S1Word w = {0, (int64_t)(uintptr_t)na};
    return w;
}

/* Compact fast path for steps == 3 wide scalar trie set (`32769..262144` with L=512, B=8). */
static S1_NOINLINE S1Word s1_arr_set_wtrie_s3(S1Arr *a, int64_t idx, int64_t val) {
    S1RcHdr *h = s1_hdr(a);
    uint64_t uidx = (uint64_t)idx;
    int64_t *r0 = (int64_t *)(a->u.t.rs);
    uint32_t s0 = (uint32_t)((uidx >> (S1_WLEAF_BITS + 2u * S1_WINNER_BITS)) & S1_WINNER_MASK);
    int64_t *r1 = (int64_t *)(uintptr_t)r0[s0];
    uint32_t s1 = (uint32_t)((uidx >> (S1_WLEAF_BITS + S1_WINNER_BITS)) & S1_WINNER_MASK);
    int64_t *r2 = (int64_t *)(uintptr_t)r1[s1];
    uint32_t s2 = (uint32_t)((uidx >> S1_WLEAF_BITS) & S1_WINNER_MASK);
    int64_t *leaf = (int64_t *)(uintptr_t)r2[s2];
    uint32_t ls = (uint32_t)(uidx & S1_WLEAF_MASK);
    if (__builtin_expect(leaf[ls] == val, 0)) {
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    int uniq = (h->rc == 1u);
    int r0u = 0;
    int r1u = 0;
    if (uniq) {
        uint64_t hm = h->meta;
        if (__builtin_expect(hm >= ((S1_ARR_FLATTEN_WRITE_W + 1ULL) << 16), 1)) {
            h->meta = hm - (S1_ARR_FLATTEN_WRITE_W << 16);
        } else if (__builtin_expect(hm >= (1ULL << 16), 0)) {
            return s1_arr_set_trie_flatten_tail(a, idx, val);
        }
        r0u = (s1_hdr(r0)->rc == 1u);
        r1u = r0u && (s1_hdr(r1)->rc == 1u);
        if (r1u && s1_hdr(r2)->rc == 1u && s1_hdr(leaf)->rc == 1u) {
            leaf[ls] = val;
            S1Word w = {0, (int64_t)(uintptr_t)a};
            return w;
        }
    }
    uint64_t lmeta = s1_chdr(leaf)->meta;
    int64_t *nleaf = s1_wleaf_alloc_nostrict(lmeta);
    s1_wleaf_copy_active(nleaf, leaf, lmeta);
    nleaf[ls] = val;
    if (r1u && s1_hdr(r2)->rc == 1u) {
        s1_hdr(leaf)->rc -= 1u;
        r2[s2] = (int64_t)(uintptr_t)nleaf;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    int64_t *nr2 = s1_winner_clone_nostrict(r2, s2, nleaf);
    if (r1u) {
        s1_hdr(r2)->rc -= 1u;
        r1[s1] = (int64_t)(uintptr_t)nr2;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    int64_t *nr1 = s1_winner_clone_nostrict(r1, s1, nr2);
    if (r0u) {
        s1_hdr(r1)->rc -= 1u;
        r0[s0] = (int64_t)(uintptr_t)nr1;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    int64_t *nr0 = s1_winner_clone_nostrict(r0, s0, nr1);
    if (uniq) {
        s1_hdr(r0)->rc -= 1u;
        a->u.t.rs = (uintptr_t)nr0;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    if (__builtin_expect(h->rc != S1_RC_IMMORTAL, 1)) h->rc -= 1u;
    int64_t len = a->len;
    S1Arr *na = (S1Arr *)s1_slab_alloc_cls(
        3u, (S1_KIND_ARR | S1_ARR_META_WIDE_TRIE | (3ULL << 4)) | (s1_arr_init_flatten_cd(len) << 16));
    na->len = len;
    na->u.t.rs = (uintptr_t)nr0;
    na->u.t.tail = NULL;
    S1Word w = {0, (int64_t)(uintptr_t)na};
    return w;
}

/* Fast iterative tail-free wide scalar trie set (`g_s1_slow_flags == 0u`, in-bounds, S1_ARR_META_WIDE_TRIE). */
static S1_NOINLINE S1Word s1_arr_set_wtrie_fast(
    S1Arr *a,
    int64_t idx,
    int64_t val,
    uint64_t meta
) {
    uint32_t m16 = (uint32_t)(meta & 0xFFFFu);
    uint32_t steps = (uint32_t)((m16 >> 4) & 31u);
    if (__builtin_expect(steps == 1u, 1)) {
        return s1_arr_set_wtrie_s1(a, idx, val);
    }
    if (__builtin_expect(steps == 2u, 1)) {
        return s1_arr_set_wtrie_s2(a, idx, val);
    }
    if (__builtin_expect(steps == 3u, 1)) {
        return s1_arr_set_wtrie_s3(a, idx, val);
    }
    S1RcHdr *h = s1_hdr(a);
    if (__builtin_expect(h->rc == 1u, 1)) {
        if (__builtin_expect(s1_arr_maybe_flatten_rc1_hdr(a, h, S1_ARR_FLATTEN_WRITE_W), 0)) {
            a->u.f.data[idx] = val;
            S1Word w = {0, (int64_t)(uintptr_t)a};
            return w;
        }
    }
    uint64_t uidx = (uint64_t)idx;
    int64_t *path[22];
    uint8_t subs[22];
    int64_t *cur = (int64_t *)(a->u.t.rs);
    if (__builtin_expect(steps == 4u, 1)) {
        path[0] = cur; uint32_t s0 = (uint32_t)((uidx >> (S1_WLEAF_BITS + 3u * S1_WINNER_BITS)) & S1_WINNER_MASK);
        subs[0] = (uint8_t)s0; cur = (int64_t *)(uintptr_t)cur[s0];
        path[1] = cur; uint32_t s1 = (uint32_t)((uidx >> (S1_WLEAF_BITS + 2u * S1_WINNER_BITS)) & S1_WINNER_MASK);
        subs[1] = (uint8_t)s1; cur = (int64_t *)(uintptr_t)cur[s1];
        path[2] = cur; uint32_t s2 = (uint32_t)((uidx >> (S1_WLEAF_BITS + 1u * S1_WINNER_BITS)) & S1_WINNER_MASK);
        subs[2] = (uint8_t)s2; cur = (int64_t *)(uintptr_t)cur[s2];
        path[3] = cur; uint32_t s3 = (uint32_t)((uidx >> S1_WLEAF_BITS) & S1_WINNER_MASK);
        subs[3] = (uint8_t)s3; cur = (int64_t *)(uintptr_t)cur[s3];
    } else if (steps > 0u) {
        uint32_t lv = S1_WLEAF_BITS + (steps - 1u) * S1_WINNER_BITS;
        for (uint32_t d = 0u; d < steps; ++d, lv -= S1_WINNER_BITS) {
            path[d] = cur;
            uint32_t sub = (uint32_t)((uidx >> lv) & S1_WINNER_MASK);
            subs[d] = (uint8_t)sub;
            cur = (int64_t *)(uintptr_t)cur[sub];
        }
    }
    uint32_t leaf_slot = (uint32_t)(uidx & S1_WLEAF_MASK);
    if (__builtin_expect(cur[leaf_slot] == val, 0)) {
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    path[steps] = cur;
    int uniq = (h->rc == 1u);
    uint32_t first_shared = 0u;
    if (uniq) {
        while (first_shared <= steps && s1_hdr(path[first_shared])->rc == 1u) first_shared += 1u;
        if (first_shared > steps) {
            cur[leaf_slot] = val;
            S1Word w = {0, (int64_t)(uintptr_t)a};
            return w;
        }
    }
    uint64_t lmeta = s1_chdr(cur)->meta;
    int64_t *nleaf = s1_wleaf_alloc_nostrict(lmeta);
    s1_wleaf_copy_active(nleaf, cur, lmeta);
    nleaf[leaf_slot] = val;
    void *child = (void *)nleaf;
    for (int d = (int)steps - 1; d >= (int)first_shared; --d) {
        child = (void *)s1_winner_clone_nostrict(path[d], subs[d], child);
    }
    if (uniq) {
        s1_hdr(path[first_shared])->rc -= 1u;
        if (first_shared == 0u) a->u.t.rs = (uintptr_t)child;
        else path[first_shared - 1u][subs[first_shared - 1u]] = (int64_t)(uintptr_t)child;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    if (__builtin_expect(h->rc != S1_RC_IMMORTAL, 1)) h->rc -= 1u;
    int64_t len = a->len;
    S1Arr *na = (S1Arr *)s1_slab_alloc_cls(3u, (uint64_t)m16 | (s1_arr_init_flatten_cd(len) << 16));
    na->len = len;
    na->u.t.rs = (uintptr_t)child;
    na->u.t.tail = NULL;
    S1Word w = {0, (int64_t)(uintptr_t)na};
    return w;
}

S1_INLINE S1ArrNode *s1_arrnode_slab_pop9(uint64_t meta) {
    void *p = s1_slab_pop(&g_s1_node_slab[9u]);
    if (__builtin_expect(p != NULL, 1)) {
        s1_hdr(p)->meta = meta;
        return (S1ArrNode *)p;
    }
    p = g_s1_node_hot[9u];
    if (__builtin_expect(p != NULL, 1)) {
        g_s1_node_hot[9u] = NULL;
        s1_hdr(p)->meta = meta;
        return (S1ArrNode *)p;
    }
    return (S1ArrNode *)s1_rc_alloc_raw_slow(sizeof(S1ArrNode), meta);
}

/* Fast iterative scalar trie set (`g_s1_slow_flags == 0u`, in-bounds, `a->len > 2`, non-flat, scalar).
 * Single downward traversal (no duplicate `s1_arr_at` lookup), zero recursion, zero `memset`,
 * and zero redundant RC dup/drop on replaced child slots along the path. */
static S1_NOINLINE S1Word s1_arr_set_trie_scalar_fast(
    S1Arr *a,
    S1RcHdr *h,
    uint64_t meta,
    int64_t idx,
    int64_t val
) {
    if (__builtin_expect(s1_arr_maybe_flatten_rc1(a, S1_ARR_FLATTEN_WRITE_W), 0)) {
        a->u.f.data[idx] = val;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    int64_t len = a->len;
    int64_t toff = (len - 1) & ~7LL;
    int uniq = (h->rc == 1u);
    uint32_t leaf_slot = (uint32_t)(idx & 7);
    if (__builtin_expect(idx >= toff, 0)) {
        S1ArrNode *old_tail = a->u.t.tail;
        if (__builtin_expect(old_tail->slots[leaf_slot] == val, 0)) {
            S1Word w = {0, (int64_t)(uintptr_t)a};
            return w;
        }
        if (uniq && s1_hdr(old_tail)->rc == 1u) {
            old_tail->slots[leaf_slot] = val;
            S1Word w = {0, (int64_t)(uintptr_t)a};
            return w;
        }
        S1ArrNode *nt = (S1ArrNode *)s1_slab_alloc_cls(9u, (uint64_t)S1_KIND_ARR_LEAF);
        memcpy(nt, old_tail, sizeof(S1ArrNode));
        nt->slots[leaf_slot] = val;
        if (uniq) {
            s1_hdr(old_tail)->rc -= 1u;
            a->u.t.tail = nt;
            S1Word w = {0, (int64_t)(uintptr_t)a};
            return w;
        }
        S1ArrNode *root = (S1ArrNode *)(a->u.t.rs);
        if (root != NULL) s1_hdr(root)->rc += 1u;
        if (__builtin_expect(h->rc != S1_RC_IMMORTAL, 1)) h->rc -= 1u;
        S1Arr *na = (S1Arr *)s1_slab_alloc_cls(3u, (meta & 0xFFFFULL) | (s1_arr_init_flatten_cd(len) << 16));
        na->len = len;
        na->u.t.rs = (uintptr_t)root;
        na->u.t.tail = nt;
        S1Word w = {0, (int64_t)(uintptr_t)na};
        return w;
    }
    uint32_t steps = (uint32_t)((meta >> 4) & 31u);
    S1ArrNode *path[21];
    uint8_t subs[21];
    S1ArrNode *cur = (S1ArrNode *)(a->u.t.rs);
    if (__builtin_expect(steps == 4u, 1)) {
        path[0] = cur; uint32_t s0 = (uint32_t)((idx >> 12) & 7); subs[0] = (uint8_t)s0;
        cur = (S1ArrNode *)(uintptr_t)cur->slots[s0];
        path[1] = cur; uint32_t s1 = (uint32_t)((idx >> 9) & 7); subs[1] = (uint8_t)s1;
        cur = (S1ArrNode *)(uintptr_t)cur->slots[s1];
        path[2] = cur; uint32_t s2 = (uint32_t)((idx >> 6) & 7); subs[2] = (uint8_t)s2;
        cur = (S1ArrNode *)(uintptr_t)cur->slots[s2];
        path[3] = cur; uint32_t s3 = (uint32_t)((idx >> 3) & 7); subs[3] = (uint8_t)s3;
        cur = (S1ArrNode *)(uintptr_t)cur->slots[s3];
    } else if (__builtin_expect(steps == 3u, 1)) {
        path[0] = cur; uint32_t s0 = (uint32_t)((idx >> 9) & 7); subs[0] = (uint8_t)s0;
        cur = (S1ArrNode *)(uintptr_t)cur->slots[s0];
        path[1] = cur; uint32_t s1 = (uint32_t)((idx >> 6) & 7); subs[1] = (uint8_t)s1;
        cur = (S1ArrNode *)(uintptr_t)cur->slots[s1];
        path[2] = cur; uint32_t s2 = (uint32_t)((idx >> 3) & 7); subs[2] = (uint8_t)s2;
        cur = (S1ArrNode *)(uintptr_t)cur->slots[s2];
    } else {
        uint32_t lv = steps * 3u;
        for (uint32_t d = 0u; d < steps; ++d, lv -= 3u) {
            path[d] = cur;
            uint32_t sub = (uint32_t)((idx >> lv) & 7);
            subs[d] = (uint8_t)sub;
            cur = (S1ArrNode *)(uintptr_t)cur->slots[sub];
        }
    }
    if (__builtin_expect(cur->slots[leaf_slot] == val, 0)) {
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    path[steps] = cur;
    uint32_t first_shared = 0u;
    if (uniq) {
        while (first_shared <= steps && s1_hdr(path[first_shared])->rc == 1u) first_shared += 1u;
        if (first_shared > steps) {
            cur->slots[leaf_slot] = val;
            S1Word w = {0, (int64_t)(uintptr_t)a};
            return w;
        }
    }
    S1ArrNode *nleaf = (S1ArrNode *)s1_slab_alloc_cls(9u, (uint64_t)S1_KIND_ARR_LEAF);
    memcpy(nleaf, cur, sizeof(S1ArrNode));
    nleaf->slots[leaf_slot] = val;
    S1ArrNode *child = nleaf;
    for (int d = (int)steps - 1; d >= (int)first_shared; --d) {
        const S1ArrNode *src = path[d];
        uint32_t sub = subs[d];
        S1ArrNode *ni = s1_arrnode_slab_pop9((uint64_t)S1_KIND_ARR_INNER);
        const int64_t *src_s = src->slots;
        int64_t *dst_s = ni->slots;
        int64_t w7 = src_s[7];
        if (__builtin_expect(w7 != 0, 1)) {
            memcpy(dst_s, src_s, 64u);
            ni->used = 0;
            for (uint32_t j = 0u; j < 8u; ++j) {
                if (j != sub) s1_hdr((void *)(uintptr_t)src_s[j])->rc += 1u;
            }
            dst_s[sub] = (int64_t)(uintptr_t)child;
        } else {
            memcpy(dst_s, src_s, 64u);
            ni->used = 0;
            for (uint32_t j = 0u; j < 7u; ++j) {
                int64_t w = src_s[j];
                if (w == 0) break;
                if (j != sub) s1_hdr((void *)(uintptr_t)w)->rc += 1u;
            }
            dst_s[sub] = (int64_t)(uintptr_t)child;
        }
        child = ni;
    }
    if (uniq) {
        s1_hdr(path[first_shared])->rc -= 1u;
        if (first_shared == 0u) a->u.t.rs = (uintptr_t)child;
        else path[first_shared - 1u]->slots[subs[first_shared - 1u]] = (int64_t)(uintptr_t)child;
        S1Word w = {0, (int64_t)(uintptr_t)a};
        return w;
    }
    S1ArrNode *tail = a->u.t.tail;
    s1_hdr(tail)->rc += 1u;
    if (__builtin_expect(h->rc != S1_RC_IMMORTAL, 1)) h->rc -= 1u;
    S1Arr *na = (S1Arr *)s1_slab_alloc_cls(3u, (meta & 0xFFFFULL) | (s1_arr_init_flatten_cd(len) << 16));
    na->len = len;
    na->u.t.rs = (uintptr_t)child;
    na->u.t.tail = tail;
    S1Word w = {0, (int64_t)(uintptr_t)na};
    return w;
}

static S1_NOINLINE S1Word s1_arr_set_checked_rc_nonscalar(
    int64_t a_ptr,
    int64_t idx,
    int64_t val,
    int64_t oob_tag,
    int64_t elem_rc_i
) {
    S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
    S1RcHdr *h = s1_hdr(a);
    uint64_t meta = h->meta;
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        s1_rt_fatal("s1_arr_set_checked_rc", "cannot mutate packed f32 or unboxed array via generic set");
    }
    if (__builtin_expect((meta & S1_ARR_META_FLAT) == 0u, 1)) {
        if (__builtin_expect(((meta & 8u) | (uint64_t)elem_rc_i) == 0u && a->len > 2, 1)) {
            return s1_arr_set_trie_scalar_fast(a, h, meta, idx, val);
        }
        return s1_arr_set_checked_rc_slow(a_ptr, idx, val, oob_tag, elem_rc_i);
    }
    if (__builtin_expect(h->rc == 1u, 1)) {
        if ((meta & 8u) == 0u && elem_rc_i != 0) h->meta = meta | 8u;
        s1_arr_decay_shared_cow(h);
        int64_t old = a->u.f.data[idx];
        a->u.f.data[idx] = val;
        if (((meta & 8u) != 0u || elem_rc_i != 0) && old != 0) {
            S1RcHdr *oh = s1_hdr((void *)(uintptr_t)old);
#if S1_X86_64_GNU_ASM
            __asm__ goto(
                "cmpq $1, %0\n\t"
                "je %l[set_old_one]\n\t"
                "jl %l[set_old_done]\n\t"
                "subq $1, %0"
                :
                : "m"(oh->rc)
                : "cc", "memory"
                : set_old_one, set_old_done
            );
            goto set_old_done;
        set_old_one:
            return s1_arr_set_drop_old_rc(a_ptr, old);
        set_old_done:;
#else
            if (__builtin_expect((int64_t)oh->rc > 1, 1)) {
                oh->rc -= 1u;
            } else if (oh->rc == 1u) {
                return s1_arr_set_drop_old_rc(a_ptr, old);
            }
#endif
        }
        S1Word w = {0, a_ptr};
        return w;
    }
    return s1_arr_set_checked_rc_slow(a_ptr, idx, val, oob_tag, elem_rc_i);
}

S1Word s1_arr_set_checked_rc(int64_t a_ptr, int64_t idx, int64_t val, int64_t oob_tag, int64_t elem_rc_i) {
    if (__builtin_expect(a_ptr > g_s1_fast_ptr_floor, 1)) {
        S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
        if (__builtin_expect((uint64_t)idx < (uint64_t)a->len, 1)) {
            S1RcHdr *h = s1_hdr(a);
            uint64_t diff = (h->meta ^ (S1_KIND_ARR | S1_ARR_META_FLAT)) | (uint64_t)elem_rc_i;
            if (__builtin_expect(diff == 0u, 1)) {
                if (__builtin_expect(h->rc == 1u, 1)) {
                    a->u.f.data[idx] = val;
                    S1Word w = {0, a_ptr};
                    return w;
                }
                return s1_arr_set_cow_flat_scalar(a_ptr, idx, val, oob_tag);
            }
            if (__builtin_expect(elem_rc_i == 0, 1)) {
                uint64_t meta = diff ^ (S1_KIND_ARR | S1_ARR_META_FLAT);
                if (__builtin_expect((meta & S1_ARR_META_WIDE_TRIE) != 0u, 1)) {
                    return s1_arr_set_wtrie_fast(a, idx, val, meta);
                }
            }
            return s1_arr_set_checked_rc_nonscalar(a_ptr, idx, val, oob_tag, elem_rc_i);
        }
    }
    return s1_arr_set_checked_rc_slow(a_ptr, idx, val, oob_tag, elem_rc_i);
}

/* Perceus `rc == 1` in-place array pop.
 * Ownership: `a_ptr` OWNED; returns OWNED pair `(new_arr, last_elem)` or `empty_tag`. */

S1Word s1_arr_set_checked(int64_t a_ptr, int64_t idx, int64_t val, int64_t oob_tag) {
    return s1_arr_set_checked_rc(a_ptr, idx, val, oob_tag, 0);
}

/* --- 3b. @min_aws ECS v0.9.1 Runtime Primitives (packed [f32], @unboxed, swap-out, @borrowed) --- */
#define S1_ECS_V091_API
#include "rt_shim_ecs_v091.h"
#undef S1_ECS_V091_API

static S1_NOINLINE S1Word s1_wtrie_pop_owned(S1Arr *a) {
    int64_t len = a->len;
    int64_t nlen = len - 1;
    uint64_t meta = s1_chdr(a)->meta;
    int64_t last = s1_wtrie_at_meta(a, nlen, meta);
    if (g_s1_bigint_active != 0) s1_int_dup(last);
    if (nlen == 0) {
        s1_rc_drop((int64_t)(uintptr_t)a);
        S1Word w = {0, s1_box_pair_rc(s1_arr_empty(), last, (int64_t)S1_PAIR_W0_RC)};
        return w;
    }
    int uniq = s1_is_unique(a);
    uint32_t steps = (uint32_t)((meta >> 4) & 31u);
    int64_t *path[22];
    uint8_t subs[22];
    int64_t *cur = (int64_t *)(a->u.t.rs);
    if (steps > 0u) {
        uint32_t lv = S1_WLEAF_BITS + (steps - 1u) * S1_WINNER_BITS;
        for (uint32_t d = 0u; d < steps; ++d, lv -= S1_WINNER_BITS) {
            path[d] = cur;
            uint32_t sub = (uint32_t)(((uint64_t)nlen >> lv) & S1_WINNER_MASK);
            subs[d] = (uint8_t)sub;
            cur = (int64_t *)(uintptr_t)cur[sub];
        }
    }
    uint32_t new_used = (uint32_t)((uint64_t)nlen & S1_WLEAF_MASK);
    if (new_used != 0u) {
        path[steps] = cur;
        uint32_t k = 0u;
        if (uniq) {
            while (k <= steps && s1_is_unique(path[k])) k += 1u;
            if (k > steps) {
                if (g_s1_bigint_active != 0) s1_int_drop(cur[new_used]);
                cur[new_used] = 0;
                s1_hdr(cur)->meta = s1_meta_pack(S1_KIND_ARR_LEAF, S1_ARR_AUX_WIDE_TRIE, (uint64_t)new_used);
                a->len = nlen;
                S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)a, last, (int64_t)S1_PAIR_W0_RC)};
                return w;
            }
        }
        int64_t *nleaf = s1_wleaf_alloc(new_used);
        s1_copy_i64_fast(nleaf, cur, (size_t)new_used);
        memset(nleaf + new_used, 0, (size_t)(S1_WLEAF_N - new_used) * sizeof(int64_t));
        if (g_s1_bigint_active != 0) {
            for (uint32_t j = 0u; j < new_used; ++j) s1_int_dup(nleaf[j]);
        }
        void *child = (void *)nleaf;
        for (int d = (int)steps - 1; d >= (int)k; --d) {
            const int64_t *src = path[d];
            uint32_t sub = subs[d];
            int64_t *ni = (int64_t *)s1_slab_alloc_cls(S1_WINNER_N, S1_WINN_META);
            s1_copy_i64_fast(ni, src, S1_WINNER_N);
            for (uint32_t j = 0u; j < S1_WINNER_N; ++j) {
                if (j != sub && ni[j] != 0) s1_rc_dup(ni[j]);
            }
            ni[sub] = (int64_t)(uintptr_t)child;
            child = (void *)ni;
        }
        if (uniq) {
            s1_rc_drop((int64_t)(uintptr_t)path[k]);
            if (k == 0u) a->u.t.rs = (uintptr_t)child;
            else path[k - 1u][subs[k - 1u]] = (int64_t)(uintptr_t)child;
            a->len = nlen;
            S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)a, last, (int64_t)S1_PAIR_W0_RC)};
            return w;
        }
        s1_rc_drop((int64_t)(uintptr_t)a);
        S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)s1_arr_alloc_wtrie(nlen, steps, child), last, (int64_t)S1_PAIR_W0_RC)};
        return w;
    }
    int prune_d = (int)steps - 1;
    while (prune_d > 0 && subs[prune_d] == 0u) prune_d -= 1;
    uint32_t k = 0u;
    if (uniq) {
        while (k <= (uint32_t)prune_d && s1_is_unique(path[k])) k += 1u;
    }
    void *nroot_v = (void *)(a->u.t.rs);
    if (uniq && k > (uint32_t)prune_d) {
        s1_rc_drop(path[prune_d][subs[prune_d]]);
        path[prune_d][subs[prune_d]] = 0;
    } else {
        void *child = NULL;
        for (int d = prune_d; d >= (int)k; --d) {
            const int64_t *src = path[d];
            uint32_t sub = subs[d];
            int64_t *ni = (int64_t *)s1_slab_alloc_cls(S1_WINNER_N, S1_WINN_META);
            s1_copy_i64_fast(ni, src, S1_WINNER_N);
            for (uint32_t j = 0u; j < S1_WINNER_N; ++j) {
                if (j != sub && ni[j] != 0) s1_rc_dup(ni[j]);
            }
            ni[sub] = (int64_t)(uintptr_t)child;
            child = (void *)ni;
        }
        if (uniq) {
            s1_rc_drop((int64_t)(uintptr_t)path[k]);
            if (k == 0u) nroot_v = child;
            else path[k - 1u][subs[k - 1u]] = (int64_t)(uintptr_t)child;
        } else {
            s1_rc_drop((int64_t)(uintptr_t)a);
            nroot_v = child;
        }
    }
    uint32_t nsteps = steps;
    while (nsteps > 0u) {
        int64_t *rn = (int64_t *)nroot_v;
        if (rn[1] != 0) break;
        void *ch0 = (void *)(uintptr_t)rn[0];
        if (s1_is_unique(rn)) {
            rn[0] = 0;
            s1_rc_drop((int64_t)(uintptr_t)rn);
        } else {
            s1_rc_dup((int64_t)(uintptr_t)ch0);
            s1_rc_drop((int64_t)(uintptr_t)rn);
        }
        nroot_v = ch0;
        nsteps -= 1u;
    }
    if (uniq) {
        a->len = nlen;
        a->u.t.rs = (uintptr_t)nroot_v;
        s1_hdr(a)->meta = s1_meta_pack(S1_KIND_ARR, S1_ARR_AUX_WIDE_TRIE | (nsteps << 1), s1_hdr_hi48(s1_hdr(a)));
        S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)a, last, (int64_t)S1_PAIR_W0_RC)};
        return w;
    }
    S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)s1_arr_alloc_wtrie(nlen, nsteps, nroot_v), last, (int64_t)S1_PAIR_W0_RC)};
    return w;
}

S1Word s1_arr_pop_checked(int64_t a_ptr, int64_t empty_tag) {
    if (a_ptr == 0) a_ptr = s1_arr_empty();
    S1Arr *a = (S1Arr *)(uintptr_t)a_ptr;
    uint32_t elem_rc = s1_arr_elem_rc(a);
    int64_t pair_mode = elem_rc ? (int64_t)S1_PAIR_BOTH_RC : (int64_t)S1_PAIR_W0_RC;
    if (a->len <= 0) {
        s1_rc_drop(a_ptr);
        S1Word w = {empty_tag, 0};
        return w;
    }
    int uniq = s1_is_unique(a);
    uint64_t meta = s1_chdr(a)->meta;
    if (__builtin_expect((meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        s1_rt_fatal("s1_arr_pop_checked", "cannot pop packed f32 or unboxed array via generic s1_arr_pop_checked");
    }
    if (__builtin_expect((meta & S1_ARR_META_FLAT) != 0u, 1)) {
        int64_t nlen = a->len - 1;
        int64_t last = a->u.f.data[nlen];
        if (__builtin_expect(uniq, 1)) {
            s1_arr_decay_shared_cow(s1_hdr(a));
            a->u.f.data[nlen] = 0;
            a->len = nlen;
            if (nlen == 0) {
                s1_rc_drop(a_ptr);
                S1Word w = {0, s1_box_pair_rc(s1_arr_empty(), last, pair_mode)};
                return w;
            }
            S1Word w = {0, s1_box_pair_rc(a_ptr, last, pair_mode)};
            return w;
        }
        if (nlen == 0) {
            s1_dup_elem(last, elem_rc);
            s1_rc_drop(a_ptr);
            S1Word w = {0, s1_box_pair_rc(s1_arr_empty(), last, pair_mode)};
            return w;
        }
        if (s1_arr_cow_should_promote(a->len, meta, elem_rc)) {
            S1Arr *tr = s1_arr_flat_to_trie(a, elem_rc);
            s1_rc_drop(a_ptr);
            a_ptr = (int64_t)(uintptr_t)tr;
            a = tr;
            uniq = 1;
        } else {
            s1_dup_elem(last, elem_rc);
            uint32_t extra = (a->len > 512) ? S1_ARR_AUX_SHARED_COW : 0u;
            uint64_t prev_s = s1_arr_cow_strikes(meta);
            S1Arr *na = s1_arr_alloc_flat(nlen, s1_arr_next_cap(nlen), elem_rc, extra);
            if (extra != 0u) s1_arr_cow_record_strike(s1_hdr(a), s1_hdr(na), nlen, prev_s);
            memcpy(na->u.f.data, a->u.f.data, (size_t)nlen * sizeof(int64_t));
            if (elem_rc) {
                for (int64_t i = 0; i < nlen; ++i) s1_rc_dup(na->u.f.data[i]);
            } else if (g_s1_bigint_active != 0) {
                for (int64_t i = 0; i < nlen; ++i) s1_int_dup(na->u.f.data[i]);
            }
            s1_rc_drop(a_ptr);
            S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)na, last, pair_mode)};
            return w;
        }
    }
    if ((s1_chdr(a)->meta & S1_ARR_META_WIDE_TRIE) != 0u) {
        return s1_wtrie_pop_owned(a);
    }
    if (a->len == 1) {
        int64_t last = a->u.inl[0];
        if (uniq) {
            a->len = 0; a->u.inl[0] = 0;
            s1_rc_drop(a_ptr);
        } else {
            s1_dup_elem(last, elem_rc);
            s1_rc_drop(a_ptr);
        }
        S1Word w = {0, s1_box_pair_rc(s1_arr_empty(), last, pair_mode)};
        return w;
    }
    if (a->len == 2) {
        int64_t last = a->u.inl[1];
        if (uniq) {
            a->len = 1; a->u.inl[1] = 0;
            S1Word w = {0, s1_box_pair_rc(a_ptr, last, pair_mode)};
            return w;
        }
        int64_t v0 = a->u.inl[0];
        s1_dup_elem(v0, elem_rc);
        s1_dup_elem(last, elem_rc);
        s1_rc_drop(a_ptr);
        S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)s1_arr_alloc_inl(1, v0, 0, elem_rc), last, pair_mode)};
        return w;
    }
    if (a->len == 3) {
        S1ArrNode *tl = a->u.t.tail;
        int64_t v0 = tl->slots[0], v1 = tl->slots[1], last = tl->slots[2];
        s1_dup_elem(v0, elem_rc);
        s1_dup_elem(v1, elem_rc);
        s1_dup_elem(last, elem_rc);
        s1_rc_drop(a_ptr);
        S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)s1_arr_alloc_inl(2, v0, v1, elem_rc), last, pair_mode)};
        return w;
    }
    int64_t nlen = a->len - 1;
    int64_t toff = s1_tail_off(a->len);
    S1ArrNode *old_tail = a->u.t.tail;
    int64_t last = old_tail->slots[nlen & 7];
    S1ArrNode *root = s1_arr_root(a);
    int64_t shift = s1_arr_shift(a);
    if (nlen > toff) {
        if (uniq && s1_is_unique(old_tail)) {
            old_tail->slots[nlen & 7] = 0;
            old_tail->used = nlen - toff;
            a->len = nlen;
            S1Word w = {0, s1_box_pair_rc(a_ptr, last, pair_mode)};
            return w;
        }
        s1_dup_elem(last, elem_rc);
        S1ArrNode *nt = s1_leaf_clone_rc(old_tail, nlen - toff, elem_rc);
        if (uniq) {
            s1_rc_drop((int64_t)(uintptr_t)old_tail);
            a->len = nlen; a->u.t.tail = nt;
            S1Word w = {0, s1_box_pair_rc(a_ptr, last, pair_mode)};
            return w;
        }
        if (root != NULL) s1_rc_dup((int64_t)(uintptr_t)root);
        s1_rc_drop(a_ptr);
        S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)s1_arr_alloc_tree(nlen, shift, root, nt, elem_rc), last, pair_mode)};
        return w;
    }
    s1_dup_elem(last, elem_rc);
    S1ArrNode *nt = s1_leaf_for(a, nlen - 1);
    s1_rc_dup((int64_t)(uintptr_t)nt);
    int64_t nshift = shift;
    S1ArrNode *moved_root = root;
    if (!uniq) {
        if (moved_root != NULL) s1_rc_dup((int64_t)(uintptr_t)moved_root);
        s1_rc_drop(a_ptr);
    } else {
        s1_rc_drop((int64_t)(uintptr_t)old_tail);
        a->u.t.rs = 0; a->u.t.tail = NULL;
    }
    S1ArrNode *nroot = NULL;
    if (nshift == 0) {
        if (moved_root != NULL) s1_rc_drop((int64_t)(uintptr_t)moved_root);
        nroot = NULL;
    } else {
        nroot = s1_pop_tail_owned(nshift, moved_root, nlen - 1, elem_rc);
    }
    if (nroot != NULL && nshift > 0 && nroot->slots[1] == 0) {
        S1ArrNode *child0 = (S1ArrNode *)(uintptr_t)nroot->slots[0];
        if (s1_is_unique(nroot)) {
            nroot->slots[0] = 0;
            s1_rc_drop((int64_t)(uintptr_t)nroot);
        } else {
            s1_rc_dup((int64_t)(uintptr_t)child0);
            s1_rc_drop((int64_t)(uintptr_t)nroot);
        }
        nroot = child0;
        nshift -= 3;
    }
    if (uniq) {
        a->len = nlen; s1_arr_set_rs(a, nroot, nshift); a->u.t.tail = nt;
        S1Word w = {0, s1_box_pair_rc(a_ptr, last, pair_mode)};
        return w;
    }
    S1Word w = {0, s1_box_pair_rc((int64_t)(uintptr_t)s1_arr_alloc_tree(nlen, nshift, nroot, nt, elem_rc), last, pair_mode)};
    return w;
}

int64_t s1_arr_slice(int64_t a_ptr, int64_t lo, int64_t hi) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    if (__builtin_expect((s1_chdr(a)->meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u, 0)) {
        s1_rt_fatal("s1_arr_slice", "cannot slice packed f32 or unboxed array via generic s1_arr_slice");
    }
    lo = s1_idx_clamp_i64(lo);
    hi = s1_idx_clamp_i64(hi);
    if (lo < 0) lo = 0;
    if (hi > a->len) hi = a->len;
    if (lo >= hi) return s1_arr_empty();
    if (lo == 0 && hi == a->len) {
        s1_rc_dup((int64_t)(uintptr_t)a);
        return (int64_t)(uintptr_t)a;
    }
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t n = hi - lo;
    S1Arr *na = s1_arr_alloc_flat(n, s1_arr_next_cap(n), erc, 0u);
    if (s1_arr_is_flat(a)) {
        s1_copy_i64_fast(na->u.f.data, a->u.f.data + lo, (size_t)n);
    } else {
        for (int64_t i = 0; i < n; ++i) na->u.f.data[i] = s1_arr_at(a, lo + i);
    }
    if (erc) {
        for (int64_t i = 0; i < n; ++i) s1_rc_dup(na->u.f.data[i]);
    } else if (g_s1_bigint_active != 0) {
        for (int64_t i = 0; i < n; ++i) s1_int_dup(na->u.f.data[i]);
    }
    return (int64_t)(uintptr_t)na;
}

static int s1_arr_is_boxed_scalar_pairs(const S1Arr *x) {
    if (x->len == 0 || !s1_arr_elem_rc(x)) return 0;
    int64_t v0 = s1_arr_at(x, 0);
    if (v0 == 0) return 0;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)v0);
    if (s1_hdr_kind(h) != S1_KIND_PAIR) return 0;
    const int64_t *pw = (const int64_t *)(uintptr_t)v0;
    return pw[0] == 0
        && !(s1_hdr_aux(h) == S1_PAIR_NONE && s1_hdr_hi48(h) == S1_PAIR_HI_RANGE)
        && !s1_pair_w1_is_rc(h, pw);
}

static int64_t s1_unbox_scalar_pair_val(int64_t v) {
    if (v != 0) {
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)v);
        if (s1_hdr_kind(h) == S1_KIND_PAIR) {
            const int64_t *pw = (const int64_t *)(uintptr_t)v;
            int64_t inner = pw[0] == 0 ? pw[1] : 0;
            s1_int_dup(inner);
            return inner;
        }
    }
    s1_int_dup(v);
    return v;
}

int64_t s1_arr_concat(int64_t a_ptr, int64_t b_ptr) {
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : g_empty_arr_ptr;
    if (__builtin_expect(
            ((s1_chdr(b)->meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u) ||
            (a_ptr != 0 && (s1_chdr((const S1Arr *)(uintptr_t)a_ptr)->meta & (S1_ARR_META_PACKED_F32 | S1_ARR_META_UNBOXED)) != 0u),
            0)) {
        s1_rt_fatal("s1_arr_concat", "cannot concat packed f32 or unboxed array via generic s1_arr_concat");
    }
    if (b->len == 0) {
        int64_t r = a_ptr != 0 ? a_ptr : s1_arr_empty();
        s1_rc_dup(r);
        return r;
    }
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    if (a->len == 0) {
        s1_rc_dup((int64_t)(uintptr_t)b);
        return (int64_t)(uintptr_t)b;
    }
    uint32_t a_rc = s1_arr_elem_rc(a);
    uint32_t b_rc = s1_arr_elem_rc(b);
    if (a_rc != b_rc) {
        if (a_rc && !b_rc && s1_arr_is_boxed_scalar_pairs(a)) {
            int64_t out = s1_arr_empty();
            for (int64_t i = 0; i < a->len; ++i) {
                out = s1_arr_push_rc(out, s1_unbox_scalar_pair_val(s1_arr_at(a, i)), 0);
            }
            for (int64_t i = 0; i < b->len; ++i) {
                int64_t v = s1_arr_at(b, i);
                s1_int_dup(v);
                out = s1_arr_push_rc(out, v, 0);
            }
            return out;
        }
        if (!a_rc && b_rc && s1_arr_is_boxed_scalar_pairs(b)) {
            int64_t out = (int64_t)(uintptr_t)a;
            s1_rc_dup(out);
            for (int64_t i = 0; i < b->len; ++i) {
                out = s1_arr_push_rc(out, s1_unbox_scalar_pair_val(s1_arr_at(b, i)), 0);
            }
            return out;
        }
        int64_t out = s1_arr_empty();
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t v = s1_arr_at(a, i);
            s1_dup_elem(v, a_rc);
            out = s1_arr_push_rc(out, v, (int64_t)a_rc);
        }
        for (int64_t i = 0; i < b->len; ++i) {
            int64_t v = s1_arr_at(b, i);
            s1_dup_elem(v, b_rc);
            out = s1_arr_push_rc(out, v, (int64_t)b_rc);
        }
        return out;
    }
    int64_t n = a->len + b->len;
    S1Arr *na = s1_arr_alloc_flat(n, s1_arr_next_cap(n), a_rc, 0u);
    if (s1_arr_is_flat(a)) {
        s1_copy_i64_fast(na->u.f.data, a->u.f.data, (size_t)a->len);
    } else {
        for (int64_t i = 0; i < a->len; ++i) na->u.f.data[i] = s1_arr_at(a, i);
    }
    if (s1_arr_is_flat(b)) {
        s1_copy_i64_fast(na->u.f.data + a->len, b->u.f.data, (size_t)b->len);
    } else {
        for (int64_t i = 0; i < b->len; ++i) na->u.f.data[a->len + i] = s1_arr_at(b, i);
    }
    if (a_rc) {
        for (int64_t i = 0; i < n; ++i) s1_rc_dup(na->u.f.data[i]);
    } else if (g_s1_bigint_active != 0) {
        for (int64_t i = 0; i < n; ++i) s1_int_dup(na->u.f.data[i]);
    }
    return (int64_t)(uintptr_t)na;
}

int64_t s1_val_eq(int64_t a, int64_t b);
static int64_t s1_val_eq_rc(int64_t a, int64_t b, int a_rc, int b_rc);
static int s1_val_cmp_rc(int64_t a, int64_t b, int a_rc, int b_rc);
static inline int s1_val_cmp(int64_t a, int64_t b) { return s1_val_cmp_rc(a, b, -1, -1); }
int64_t s1_int_cmp_slow(int64_t a, int64_t b, int64_t cc);

static inline int s1_scalar_eq(int64_t a, int64_t b) {
    if (a == b) return 1;
    if (__builtin_expect(g_s1_bigint_active == 0, 1)) return 0;
    return s1_int_cmp_slow(a, b, 4) != 0;
}

static inline int s1_f64_bits_eq(int64_t ba, int64_t bb) {
    double da = 0.0, db = 0.0;
    memcpy(&da, &ba, sizeof(da));
    memcpy(&db, &bb, sizeof(db));
    return da == db ? 1 : 0;
}

static inline int s1_f64_bits_cmp(int64_t ba, int64_t bb) {
    double da = 0.0, db = 0.0;
    memcpy(&da, &ba, sizeof(da));
    memcpy(&db, &bb, sizeof(db));
    int na = (da != da), nb = (db != db);
    if (na || nb) return na - nb;
    if (da < db) return -1;
    if (da > db) return 1;
    uint64_t sa = ((uint64_t)ba) >> 63;
    uint64_t sb = ((uint64_t)bb) >> 63;
    if (sa != sb) return sa > sb ? -1 : 1;
    return 0;
}

int64_t s1_arr_eq(int64_t a_ptr, int64_t b_ptr);
int64_t s1_arr_eq_f64(int64_t a_ptr, int64_t b_ptr) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : g_empty_arr_ptr;
    if (__builtin_expect(
            s1_arr_is_packed_f32(a) || s1_arr_is_packed_f32(b) ||
            s1_arr_is_unboxed(a) || s1_arr_is_unboxed(b),
            0)) {
        return s1_arr_eq(a_ptr, b_ptr);
    }
    if (a->len != b->len) return 0;
    for (int64_t i = 0; i < a->len; ++i) {
        if (!s1_f64_bits_eq(s1_arr_at(a, i), s1_arr_at(b, i))) return 0;
    }
    return 1;
}

enum {
    S1_EQ_MODE_SCALAR = 0,
    S1_EQ_MODE_STR = 1,
    S1_EQ_MODE_F64 = 2,
    S1_EQ_MODE_VAL = 3,
    S1_EQ_MODE_ARR_F64 = 4,
    S1_EQ_MODE_BOX_FMASK = 5,
    S1_EQ_MODE_DESC_TAG = 6
};

enum {
    S1_SORT_KIND_INT = 0,
    S1_SORT_KIND_STR = 1,
    S1_SORT_KIND_F64 = 2,
    S1_SORT_KIND_RAT = 3,
    S1_SORT_KIND_VAL = 4,
    S1_SORT_KIND_DESC = 6
};

enum {
    S1_OP_INT_ADD = 0,
    S1_OP_INT_SUB = 1,
    S1_OP_INT_MUL = 2,
    S1_OP_INT_DIV = 3,
    S1_OP_INT_MIN = 4,
    S1_OP_INT_MAX = 5,
    S1_OP_BOOL_AND = 6,
    S1_OP_BOOL_OR = 7,
    S1_OP_INT_BITAND = 8,
    S1_OP_INT_BITOR = 9,
    S1_OP_F64_ADD = 10,
    S1_OP_F64_SUB = 11,
    S1_OP_F64_MUL = 12,
    S1_OP_F64_DIV = 13,
    S1_OP_INT_BITXOR = 14,
    S1_OP_RAT_ADD = 15,
    S1_OP_RAT_SUB = 16,
    S1_OP_RAT_MUL = 17,
    S1_OP_RAT_DIV = 18,
    S1_OP_F64_MIN = 19,
    S1_OP_F64_MAX = 20,
    S1_OP_RAT_MIN = 21,
    S1_OP_RAT_MAX = 22
};

/* Deterministic 31-bit FNV-1a non-atom union discriminator tags (`s1_non_atom_tag_id`). */
#define S1_TAG_NA_INT      0x6939cce8LL  /* atom_tag_id("__na_int") */
#define S1_TAG_NA_BOOL     0x5862bfb3LL  /* atom_tag_id("__na_bool") */
#define S1_TAG_NA_F64      0x26cfad71LL  /* atom_tag_id("__na_f64") */
#define S1_TAG_NA_UNIT     0x131d8e05LL  /* atom_tag_id("__na_unit") */
#define S1_TAG_NA_MAINARGS 0x45d4af9fLL  /* atom_tag_id("__na_mainArgs") */
#define S1_TAG_NA_FW_F32   0x672e9a2dLL  /* atom_tag_id("__na_fw:f32") */
#define S1_TAG_NA_FW_F16   0x53293403LL  /* atom_tag_id("__na_fw:f16") */
#define S1_TAG_NA_FW_BF16  0x51b0cc9dLL  /* atom_tag_id("__na_fw:bf16") */
#define S1_TAG_NA_FW_F8E4  0x2c08fcb9LL  /* atom_tag_id("__na_fw:f8e4m3") */
#define S1_TAG_NA_FW_F8E5  0x483ba715LL  /* atom_tag_id("__na_fw:f8e5m2") */
#define S1_TAG_NA_STR      0x751d5b7eLL  /* atom_tag_id("__na_str") */
#define S1_TAG_NA_BYTES    0x34592eb2LL  /* atom_tag_id("__na_bytes") */
#define S1_TAG_NA_RAT      0x67945b1aLL  /* atom_tag_id("__na_rat") */
#define S1_TAG_NA_ISET     0x34d3b36aLL  /* atom_tag_id("__na_iset") */
#define S1_TAG_NA_ZSET     0x0aa57dddLL  /* atom_tag_id("__na_zset") */
#define S1_TAG_NA_ARRAY    0x4f99aec4LL  /* atom_tag_id("__na_array") */
#define S1_TAG_NA_MAP      0x3b115fe7LL  /* atom_tag_id("__na_map") */
#define S1_TAG_NA_SET      0x7d46b61dLL  /* atom_tag_id("__na_set") */
#define S1_TAG_NA_RECORD   0x23837d8eLL  /* atom_tag_id("__na_record") */
#define S1_TAG_NA_FN       0x17ac91e7LL  /* atom_tag_id("__na_fn") */

static inline int64_t s1_fnv1a_31_bytes(const char *s, size_t n) {
    uint32_t acc = 2166136261u;
    for (size_t i = 0u; i < n; ++i) {
        acc = ((acc ^ (uint32_t)(uint8_t)s[i]) * 16777619u) & 0x7FFFFFFFu;
    }
    return acc == 0u ? 1LL : (int64_t)acc;
}

static inline int64_t s1_tuple_v20_tag(uint32_t nw) {
    char buf[24];
    memcpy(buf, "__na_tuple:", 11u);
    size_t len = 11u;
    if (nw == 0u) {
        buf[len++] = '0';
    } else {
        char tmp[12];
        size_t t = 0u;
        uint32_t x = nw;
        while (x > 0u) { tmp[t++] = (char)('0' + (x % 10u)); x /= 10u; }
        while (t > 0u) buf[len++] = tmp[--t];
    }
    return s1_fnv1a_31_bytes(buf, len);
}

static inline int s1_tag_is_na_scalar(int64_t tag) {
    return tag == S1_TAG_NA_INT
        || tag == S1_TAG_NA_BOOL
        || tag == S1_TAG_NA_F64
        || tag == S1_TAG_NA_UNIT
        || tag == S1_TAG_NA_MAINARGS
        || tag == S1_TAG_NA_FW_F32
        || tag == S1_TAG_NA_FW_F16
        || tag == S1_TAG_NA_FW_BF16
        || tag == S1_TAG_NA_FW_F8E4
        || tag == S1_TAG_NA_FW_F8E5;
}

static inline int s1_pair_is_tagged_union_shape(const S1RcHdr *h) {
    uint32_t aux = s1_hdr_aux(h);
    return aux != S1_PAIR_W0_RC
        && aux != S1_PAIR_BOTH_RC
        && !(aux == S1_PAIR_NONE && s1_hdr_hi48(h) == S1_PAIR_HI_RANGE);
}

static inline int s1_pair_is_untagged_box(const S1RcHdr *h, const int64_t *p) {
    return p[0] == 0 && s1_pair_is_tagged_union_shape(h);
}

static inline int s1_tag_matches_rc_obj(int64_t tag, const S1RcHdr *oh) {
    if (tag == 0) return 1;
    uint32_t ok = s1_hdr_kind(oh);
    if (ok == S1_KIND_STR) {
        uint32_t oa = s1_hdr_aux(oh);
        if (oa == 0u) return tag == S1_TAG_NA_STR || tag == S1_TAG_NA_BYTES;
        if (oa == S1_AUX_RAT) return tag == S1_TAG_NA_RAT;
        if (oa == S1_AUX_ISET) return tag == S1_TAG_NA_ISET;
        return 0;
    }
    if (ok == S1_KIND_ARR) return tag == S1_TAG_NA_ARRAY;
    if (ok == S1_KIND_MAP_NODE) {
        return tag == S1_TAG_NA_ZSET || tag == S1_TAG_NA_MAP || tag == S1_TAG_NA_SET;
    }
    if (ok == S1_KIND_BOX) {
        if (tag == S1_TAG_NA_RECORD) return 1;
        return tag == s1_tuple_v20_tag(s1_hdr_aux(oh));
    }
    if (ok == S1_KIND_PAIR) return tag == S1_TAG_NA_FN;
    return 0;
}

static inline int s1_rc_pair_is_f64_nan(int64_t p_i64) {
    if (p_i64 == 0) return 0;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)p_i64);
    if (s1_hdr_kind(h) == S1_KIND_PAIR && s1_pair_is_tagged_union_shape(h)) {
        const int64_t *p = (const int64_t *)(uintptr_t)p_i64;
        if (!s1_pair_w1_is_rc(h, p) && p[0] == S1_TAG_NA_F64) {
            return !s1_f64_bits_eq(p[1], p[1]);
        }
    }
    return 0;
}

static inline int s1_desc_find_tag(
    const int64_t *desc, int64_t off, int64_t tag, int64_t *out_pid
) {
    int64_t nent = desc[off + 1];
    for (int64_t k = 0; k < nent; ++k) {
        if (desc[off + 2 + k * 2] == tag) {
            *out_pid = desc[off + 3 + k * 2];
            return 1;
        }
    }
    return 0;
}

static int s1_val_eq_scalar_vs_rc_mode(int64_t sc, int64_t rc, int expect_f64);
static int s1_val_eq_scalar_vs_rc(int64_t sc, int64_t rc);
static int s1_val_eq_desc_id_rc(
    int64_t a, int64_t b, const int64_t *desc, int64_t root_id, int init_a_rc, int init_b_rc
);
static int s1_val_cmp_desc_id_rc(
    int64_t a, int64_t b, const int64_t *desc, int64_t root_id, int init_a_rc, int init_b_rc
);

static int s1_box_eq_fmask_rc(int64_t a, int64_t b, uint64_t fmask, int a_rc, int b_rc) {
    if (a_rc == 0 && b_rc == 0) {
        return (fmask & 2ULL) ? s1_f64_bits_eq(a, b) : s1_scalar_eq(a, b);
    }
    if (a_rc == 0 && b_rc == 1) return s1_val_eq_scalar_vs_rc_mode(a, b, (fmask & 2ULL) != 0ULL);
    if (a_rc == 1 && b_rc == 0) return s1_val_eq_scalar_vs_rc_mode(b, a, (fmask & 2ULL) != 0ULL);
    if (a == 0 || b == 0) return a == b ? 1 : 0;
    if ((a_rc < 0 && !s1_is_live_rt_obj(a)) || (b_rc < 0 && !s1_is_live_rt_obj(b))) return 0;
    const S1RcHdr *ha = s1_chdr((const void *)(uintptr_t)a);
    const S1RcHdr *hb = s1_chdr((const void *)(uintptr_t)b);
    uint32_t ka = s1_hdr_kind(ha), kb = s1_hdr_kind(hb);
    if (ka != kb) {
        if (ka == S1_KIND_PAIR) {
            const int64_t *pa = (const int64_t *)(uintptr_t)a;
            if (s1_pair_is_tagged_union_shape(ha) && s1_pair_w1_is_rc(ha, pa)
                && s1_tag_matches_rc_obj(pa[0], hb)) {
                return s1_box_eq_fmask_rc(pa[1], b, fmask, 1, 1);
            }
        }
        if (kb == S1_KIND_PAIR) {
            const int64_t *pb = (const int64_t *)(uintptr_t)b;
            if (s1_pair_is_tagged_union_shape(hb) && s1_pair_w1_is_rc(hb, pb)
                && s1_tag_matches_rc_obj(pb[0], ha)) {
                return s1_box_eq_fmask_rc(a, pb[1], fmask, 1, 1);
            }
        }
        return 0;
    }
    if (ka == S1_KIND_BOX) {
        uint32_t na = s1_hdr_aux(ha), nb = s1_hdr_aux(hb);
        if (na != nb) return 0;
        uint64_t rca = s1_hdr_hi48(ha), rcb = s1_hdr_hi48(hb);
        const int64_t *pa = (const int64_t *)(uintptr_t)a;
        const int64_t *pb = (const int64_t *)(uintptr_t)b;
        for (uint32_t i = 0u; i < na; ++i) {
            int ra = i < 48u && (((rca >> i) & 1ULL) != 0ULL);
            int rb = i < 48u && (((rcb >> i) & 1ULL) != 0ULL);
            if (i < 48u && (((fmask >> i) & 1ULL) != 0ULL)) {
                if (!ra && !rb) { if (!s1_f64_bits_eq(pa[i], pb[i])) return 0; }
                else if (ra && !rb) { if (!s1_val_eq_scalar_vs_rc_mode(pb[i], pa[i], 1)) return 0; }
                else if (!ra && rb) { if (!s1_val_eq_scalar_vs_rc_mode(pa[i], pb[i], 1)) return 0; }
                else { if (!s1_box_eq_fmask_rc(pa[i], pb[i], 2ULL, 1, 1)) return 0; }
            } else {
                if (ra && rb) {
                    if (pa[i] == pb[i] ? s1_rc_pair_is_f64_nan(pa[i]) : !s1_val_eq_rc(pa[i], pb[i], 1, 1)) {
                        return 0;
                    }
                } else if (!ra && !rb) { if (!s1_scalar_eq(pa[i], pb[i])) return 0; }
                else if (ra) { if (!s1_val_eq_scalar_vs_rc(pb[i], pa[i])) return 0; }
                else { if (!s1_val_eq_scalar_vs_rc(pa[i], pb[i])) return 0; }
            }
        }
        return 1;
    }
    if (ka == S1_KIND_PAIR) {
        const int64_t *pa = (const int64_t *)(uintptr_t)a;
        const int64_t *pb = (const int64_t *)(uintptr_t)b;
        uint32_t aux_a = s1_hdr_aux(ha), aux_b = s1_hdr_aux(hb);
        int w0_rc_a = (aux_a == S1_PAIR_W0_RC || aux_a == S1_PAIR_BOTH_RC);
        int w0_rc_b = (aux_b == S1_PAIR_W0_RC || aux_b == S1_PAIR_BOTH_RC);
        int w1_rc_a = s1_pair_w1_is_rc(ha, pa);
        int w1_rc_b = s1_pair_w1_is_rc(hb, pb);
        int cross_f64 = !w0_rc_a && !w0_rc_b && !w1_rc_a && !w1_rc_b
            && s1_pair_is_tagged_union_shape(ha) && s1_pair_is_tagged_union_shape(hb)
            && ((pa[0] == 0 && pb[0] == S1_TAG_NA_F64) || (pb[0] == 0 && pa[0] == S1_TAG_NA_F64));
        if (!cross_f64) {
            if ((fmask & 1ULL) != 0ULL) { if (!s1_f64_bits_eq(pa[0], pb[0])) return 0; }
            else if (w0_rc_a && w0_rc_b) { if (!s1_val_eq_rc(pa[0], pb[0], 1, 1)) return 0; }
            else if (!w0_rc_a && !w0_rc_b) { if (!s1_scalar_eq(pa[0], pb[0])) return 0; }
            else if (w0_rc_a) { if (!s1_val_eq_scalar_vs_rc(pb[0], pa[0])) return 0; }
            else { if (!s1_val_eq_scalar_vs_rc(pa[0], pb[0])) return 0; }
        }
        if ((fmask & 2ULL) != 0ULL || cross_f64) {
            if (!w1_rc_a && !w1_rc_b) { if (!s1_f64_bits_eq(pa[1], pb[1])) return 0; }
            else if (w1_rc_a && !w1_rc_b) { if (!s1_val_eq_scalar_vs_rc_mode(pb[1], pa[1], 1)) return 0; }
            else if (!w1_rc_a && w1_rc_b) { if (!s1_val_eq_scalar_vs_rc_mode(pa[1], pb[1], 1)) return 0; }
            else { if (!s1_val_eq_rc(pa[1], pb[1], 1, 1)) return 0; }
        } else if (w1_rc_a && w1_rc_b) { if (!s1_val_eq_rc(pa[1], pb[1], 1, 1)) return 0; }
        else if (!w1_rc_a && !w1_rc_b) { if (!s1_scalar_eq(pa[1], pb[1])) return 0; }
        else if (w1_rc_a) { if (!s1_val_eq_scalar_vs_rc(pb[1], pa[1])) return 0; }
        else { if (!s1_val_eq_scalar_vs_rc(pa[1], pb[1])) return 0; }
        return 1;
    }
    return s1_val_eq_rc(a, b, a_rc, b_rc) != 0 ? 1 : 0;
}

static inline int s1_elem_eq_typed_rc(int64_t a, int64_t b, int64_t mode, int a_rc, int b_rc) {
    if (mode == S1_EQ_MODE_STR) {
        if (a_rc == 0 && b_rc == 0) return s1_scalar_eq(a, b) != 0;
        if (a_rc == 0 && b_rc == 1) return s1_val_eq_scalar_vs_rc(a, b) != 0;
        if (a_rc == 1 && b_rc == 0) return s1_val_eq_scalar_vs_rc(b, a) != 0;
        return s1_str_eq(a, b) != 0;
    }
    if (mode == S1_EQ_MODE_F64) {
        if (a_rc == 0 && b_rc == 0) return s1_f64_bits_eq(a, b);
        if (a_rc == 0 && b_rc == 1) return s1_val_eq_scalar_vs_rc_mode(a, b, 1) != 0;
        if (a_rc == 1 && b_rc == 0) return s1_val_eq_scalar_vs_rc_mode(b, a, 1) != 0;
        return s1_box_eq_fmask_rc(a, b, 2ULL, 1, 1) != 0;
    }
    if (mode == S1_EQ_MODE_ARR_F64) {
        if (a_rc == 0 && b_rc == 0) return s1_scalar_eq(a, b) != 0;
        if (a_rc == 0 && b_rc == 1) return s1_val_eq_scalar_vs_rc(a, b) != 0;
        if (a_rc == 1 && b_rc == 0) return s1_val_eq_scalar_vs_rc(b, a) != 0;
        return s1_arr_eq_f64(a, b) != 0;
    }
    if ((mode & 15LL) == S1_EQ_MODE_BOX_FMASK) {
        return s1_box_eq_fmask_rc(a, b, (uint64_t)mode >> 4, a_rc, b_rc);
    }
    if ((mode & 7LL) == S1_EQ_MODE_DESC_TAG) {
        return s1_val_eq_desc_id_rc(a, b, (const int64_t *)(uintptr_t)(mode & ~7LL), 2, a_rc, b_rc);
    }
    if (a_rc == 0 && b_rc == 0) return s1_scalar_eq(a, b) != 0;
    if (a_rc == 0 && b_rc == 1) return s1_val_eq_scalar_vs_rc(a, b) != 0;
    if (a_rc == 1 && b_rc == 0) return s1_val_eq_scalar_vs_rc(b, a) != 0;
    return s1_val_eq_rc(a, b, a_rc, b_rc) != 0;
}

int64_t s1_arr_eq(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == b_ptr) {
        if (a_ptr != 0 && s1_arr_is_packed_f32((const S1Arr *)(uintptr_t)a_ptr)) {
            const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
            const float *fa = s1_arr_f32_cbuf(a);
            for (int64_t i = 0; i < a->len; ++i) {
                if (fa[i] != fa[i]) return 0;
            }
        }
        return 1;
    }
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : g_empty_arr_ptr;
    if (a->len != b->len) return 0;
    int pf_a = s1_arr_is_packed_f32(a), pf_b = s1_arr_is_packed_f32(b);
    if (pf_a || pf_b) {
        if (pf_a != pf_b) return 0;
        const float *fa = s1_arr_f32_cbuf(a), *fb = s1_arr_f32_cbuf(b);
        for (int64_t i = 0; i < a->len; ++i) {
            if (!(fa[i] == fb[i])) return 0;
        }
        return 1;
    }
    int ub_a = s1_arr_is_unboxed(a), ub_b = s1_arr_is_unboxed(b);
    if (ub_a || ub_b) {
        if (ub_a != ub_b) return 0;
        int64_t ew_a = s1_arr_unboxed_elem_words(a), ew_b = s1_arr_unboxed_elem_words(b);
        if (ew_a != ew_b) return 0;
        int64_t total_w = a->len * ew_a;
        if (total_w == 0) return 1;
        if (g_s1_bigint_active == 0) {
            return memcmp(a->u.f.data, b->u.f.data, (size_t)total_w * sizeof(int64_t)) == 0 ? 1 : 0;
        }
        for (int64_t i = 0; i < total_w; ++i) {
            int64_t va = a->u.f.data[i], vb = b->u.f.data[i];
            if (va != vb && !s1_scalar_eq(va, vb)) return 0;
        }
        return 1;
    }
    uint32_t erc_a = s1_arr_elem_rc(a), erc_b = s1_arr_elem_rc(b);
    if (!erc_a && !erc_b && g_s1_bigint_active == 0 && s1_arr_is_flat(a) && s1_arr_is_flat(b)) {
        return a->len == 0 || memcmp(a->u.f.data, b->u.f.data, (size_t)a->len * sizeof(int64_t)) == 0 ? 1 : 0;
    }
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t va = s1_arr_at(a, i), vb = s1_arr_at(b, i);
        if (erc_a && erc_b) {
            if (va == vb) {
                if (s1_rc_pair_is_f64_nan(va)) return 0;
                continue;
            }
            if (va != 0 && vb != 0 && s1_val_eq_rc(va, vb, 1, 1)) continue;
        } else if (!erc_a && !erc_b) {
            if (va == vb || s1_scalar_eq(va, vb)) continue;
        } else if (erc_a) {
            if (s1_val_eq_scalar_vs_rc(vb, va)) continue;
        } else {
            if (s1_val_eq_scalar_vs_rc(va, vb)) continue;
        }
        return 0;
    }
    return 1;
}


static int s1_arr_f32_eq_raw(const S1Arr *a, const S1Arr *b) {
    if (a->len != b->len) return 0;
    if (a->len == 0) return 1;
    if (s1_arr_is_packed_f32(a) != s1_arr_is_packed_f32(b)) return 0;
    const float *fa = s1_arr_f32_cbuf(a), *fb = s1_arr_f32_cbuf(b);
    for (int64_t i = 0; i < a->len; ++i) {
        if (!(fa[i] == fb[i])) return 0;
    }
    return 1;
}

static int s1_f32_bits_cmp(float fa, float fb) {
    int na = (fa != fa), nb = (fb != fb);
    if (na || nb) return na - nb;
    if (fa < fb) return -1;
    if (fa > fb) return 1;
    uint32_t ba = 0u, bb = 0u;
    memcpy(&ba, &fa, sizeof(ba));
    memcpy(&bb, &fb, sizeof(bb));
    uint32_t sa = ba >> 31, sb = bb >> 31;
    if (sa != sb) return sa > sb ? -1 : 1;
    return 0;
}

static int s1_arr_f32_cmp_raw(const S1Arr *a, const S1Arr *b) {
    int pf_a = s1_arr_is_packed_f32(a), pf_b = s1_arr_is_packed_f32(b);
    if (pf_a != pf_b) return pf_a ? 1 : -1;
    int64_t m = a->len < b->len ? a->len : b->len;
    const float *fa = s1_arr_f32_cbuf(a), *fb = s1_arr_f32_cbuf(b);
    for (int64_t i = 0; i < m; ++i) {
        int c = s1_f32_bits_cmp(fa[i], fb[i]);
        if (c != 0) return c;
    }
    if (a->len != b->len) return a->len < b->len ? -1 : 1;
    return 0;
}

static int s1_arr_unboxed_eq_desc_id(const S1Arr *a, const S1Arr *b, const int64_t *desc, int64_t child_id) {
    if (a->len != b->len) return 0;
    if (a->len == 0) return 1;
    if (s1_arr_is_unboxed(a) != s1_arr_is_unboxed(b)) return 0;
    int64_t ew = s1_arr_unboxed_elem_words(a);
    if (ew != s1_arr_unboxed_elem_words(b)) return 0;
    if (desc != NULL && child_id >= 2) {
        int64_t nidx = child_id - 2;
        if (nidx >= 0 && nidx < desc[0]) {
            int64_t off = desc[1 + nidx];
            if (desc[off] == 3) {
                int64_t nf = desc[off + 1];
                for (int64_t i = 0; i < a->len; ++i) {
                    const int64_t *pa = a->u.f.data + i * ew;
                    const int64_t *pb = b->u.f.data + i * ew;
                    for (int64_t j = 0; j < ew; ++j) {
                        int64_t fid = j < nf ? desc[off + 2 + j] : 0;
                        if (fid == 1) {
                            if (!s1_f64_bits_eq(pa[j], pb[j])) return 0;
                        } else if (pa[j] != pb[j] && !s1_scalar_eq(pa[j], pb[j])) {
                            return 0;
                        }
                    }
                }
                return 1;
            }
        }
    }
    int64_t total_w = a->len * ew;
    if (g_s1_bigint_active == 0) {
        return memcmp(a->u.f.data, b->u.f.data, (size_t)total_w * sizeof(int64_t)) == 0 ? 1 : 0;
    }
    for (int64_t i = 0; i < total_w; ++i) {
        if (a->u.f.data[i] != b->u.f.data[i] && !s1_scalar_eq(a->u.f.data[i], b->u.f.data[i])) return 0;
    }
    return 1;
}

static int s1_arr_unboxed_eq_mode(const S1Arr *a, const S1Arr *b, int64_t mode) {
    if (a->len != b->len) return 0;
    if (a->len == 0) return 1;
    if (s1_arr_is_unboxed(a) != s1_arr_is_unboxed(b)) return 0;
    int64_t ew = s1_arr_unboxed_elem_words(a);
    if (ew != s1_arr_unboxed_elem_words(b)) return 0;
    if ((mode & 15LL) == S1_EQ_MODE_BOX_FMASK) {
        uint64_t fmask = (uint64_t)mode >> 4;
        for (int64_t i = 0; i < a->len; ++i) {
            const int64_t *pa = a->u.f.data + i * ew;
            const int64_t *pb = b->u.f.data + i * ew;
            for (int64_t j = 0; j < ew; ++j) {
                if (j < 48 && (((fmask >> (uint32_t)j) & 1ULL) != 0ULL)) {
                    if (!s1_f64_bits_eq(pa[j], pb[j])) return 0;
                } else if (pa[j] != pb[j] && !s1_scalar_eq(pa[j], pb[j])) {
                    return 0;
                }
            }
        }
        return 1;
    }
    if ((mode & 7LL) == S1_EQ_MODE_DESC_TAG) {
        return s1_arr_unboxed_eq_desc_id(a, b, (const int64_t *)(uintptr_t)(mode & ~7LL), 2);
    }
    return s1_arr_unboxed_eq_desc_id(a, b, NULL, 0);
}

static int s1_arr_unboxed_cmp_desc_id(const S1Arr *a, const S1Arr *b, const int64_t *desc, int64_t child_id);

int64_t s1_arr_eq_typed(int64_t a_ptr, int64_t b_ptr, int64_t mode) {
    if (mode == 0 || mode == 1 || mode == 3) return s1_arr_eq(a_ptr, b_ptr);
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : g_empty_arr_ptr;
    if (__builtin_expect(
            s1_arr_is_packed_f32(a) || s1_arr_is_packed_f32(b) ||
            s1_arr_is_unboxed(a) || s1_arr_is_unboxed(b),
            0)) {
        return s1_arr_eq(a_ptr, b_ptr);
    }
    if (a->len != b->len) return 0;
    if (s1_arr_is_packed_f32(a) || s1_arr_is_packed_f32(b)) return s1_arr_f32_eq_raw(a, b);
    if (s1_arr_is_unboxed(a) || s1_arr_is_unboxed(b)) return s1_arr_unboxed_eq_mode(a, b, mode);
    uint32_t erc_a = s1_arr_elem_rc(a), erc_b = s1_arr_elem_rc(b);
    if (mode == 2 && !erc_a && !erc_b) return s1_arr_eq_f64(a_ptr, b_ptr);
    for (int64_t i = 0; i < a->len; ++i) {
        if (!s1_elem_eq_typed_rc(s1_arr_at(a, i), s1_arr_at(b, i), mode, (int)erc_a, (int)erc_b)) return 0;
    }
    return 1;
}

int64_t s1_val_eq_typed(int64_t a, int64_t b, int64_t mode) {
    int is_sc = (mode == S1_EQ_MODE_SCALAR || mode == S1_EQ_MODE_F64);
    return s1_elem_eq_typed_rc(a, b, mode, is_sc ? 0 : 1, is_sc ? 0 : 1) ? 1 : 0;
}

int64_t s1_str_split(int64_t s_ptr, int64_t sep_ptr) {
    const S1Str *s = s1_as_str(s_ptr), *sep = s1_as_str(sep_ptr);
    int64_t out = s1_arr_empty();
    if (s->len < 0) return out;
    if (sep->len <= 0) {
        s1_rc_dup((int64_t)(uintptr_t)s);
        return s1_arr_push_rc(out, (int64_t)(uintptr_t)s, 1);
    }
    int asc = s1_str_is_ascii(s);
    int64_t start = 0, i = 0;
    while (i + sep->len <= s->len) {
        if (memcmp(s->bytes + i, sep->bytes, (size_t)sep->len) == 0) {
            int64_t seg = s1_bytes_slice((int64_t)(uintptr_t)s, start, i);
            if (asc) {
                S1Str *ss = (S1Str *)(uintptr_t)seg;
                if (ss->len > 0 && s1_chdr(ss)->rc != S1_RC_IMMORTAL) s1_hdr(ss)->meta |= S1_STR_META_ASCII;
            } else {
                s1_str_finalize_ascii((S1Str *)(uintptr_t)seg);
            }
            out = s1_arr_push_rc(out, seg, 1);
            i += sep->len; start = i;
        } else { i += 1; }
    }
    int64_t tail = s1_bytes_slice((int64_t)(uintptr_t)s, start, s->len);
    if (asc) {
        S1Str *ss = (S1Str *)(uintptr_t)tail;
        if (ss->len > 0 && s1_chdr(ss)->rc != S1_RC_IMMORTAL) s1_hdr(ss)->meta |= S1_STR_META_ASCII;
    } else {
        s1_str_finalize_ascii((S1Str *)(uintptr_t)tail);
    }
    return s1_arr_push_rc(out, tail, 1);
}

/* --- 4. Persistent AVL Tree (`Map` and `Set`, Perceus RC + `rc == 1` In-Place Reuse) --- */
int64_t s1_rat_cmp(int64_t ap, int64_t bp);
static int s1_bi_ucmp(const uint32_t *a, uint32_t alen, const uint32_t *b, uint32_t blen);

static inline int64_t s1_m_h(const S1MapNode *n) { return n ? n->height : 0; }
static inline int64_t s1_m_sz(const S1MapNode *n) { return n ? n->size : 0; }
static inline uint32_t s1_m_flags(const S1MapNode *n) {
    if (n != NULL) s1_strict_check_kind((int64_t)(uintptr_t)n, S1_KIND_MAP_NODE, "s1_m_flags");
    return n ? (s1_hdr_aux(s1_chdr(n)) & 3u) : 0u;
}

static inline int s1_scalar_cmp(int64_t a, int64_t b) {
    if (a == b) return 0;
    if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
        if (s1_int_cmp_slow(a, b, 12)) return -1; /* CC_L */
        if (s1_int_cmp_slow(a, b, 15)) return 1;  /* CC_G */
        return 0;
    }
    return a < b ? -1 : 1;
}

static int s1_arr_unboxed_cmp_desc_id(const S1Arr *a, const S1Arr *b, const int64_t *desc, int64_t child_id) {
    int ub_a = s1_arr_is_unboxed(a), ub_b = s1_arr_is_unboxed(b);
    if (ub_a != ub_b) return ub_a ? 1 : -1;
    int64_t ew_a = s1_arr_unboxed_elem_words(a), ew_b = s1_arr_unboxed_elem_words(b);
    if (ew_a != ew_b) return ew_a < ew_b ? -1 : 1;
    int64_t m = a->len < b->len ? a->len : b->len;
    if (desc != NULL && child_id >= 2) {
        int64_t nidx = child_id - 2;
        if (nidx >= 0 && nidx < desc[0]) {
            int64_t off = desc[1 + nidx];
            if (desc[off] == 3) {
                int64_t nf = desc[off + 1];
                for (int64_t i = 0; i < m; ++i) {
                    const int64_t *pa = a->u.f.data + i * ew_a;
                    const int64_t *pb = b->u.f.data + i * ew_a;
                    for (int64_t j = 0; j < ew_a; ++j) {
                        int64_t fid = j < nf ? desc[off + 2 + j] : 0;
                        int c = (fid == 1) ? s1_f64_bits_cmp(pa[j], pb[j]) : s1_scalar_cmp(pa[j], pb[j]);
                        if (c != 0) return c;
                    }
                }
                if (a->len != b->len) return a->len < b->len ? -1 : 1;
                return 0;
            }
        }
    }
    int64_t total_w = m * ew_a;
    for (int64_t i = 0; i < total_w; ++i) {
        int c = s1_scalar_cmp(a->u.f.data[i], b->u.f.data[i]);
        if (c != 0) return c;
    }
    if (a->len != b->len) return a->len < b->len ? -1 : 1;
    return 0;
}

typedef struct S1MapWalk {
    const S1MapNode *ca;
    const S1MapNode *cb;
    const S1MapNode **stka;
    const S1MapNode **stkb;
    size_t ta;
    size_t tb;
    size_t capa;
    size_t capb;
    int64_t pending_va;
    int64_t pending_vb;
    uint8_t phase;
    uint8_t krc;
    uint8_t vrc;
    uint8_t heap_self;
    const S1MapNode *inline_a[64];
    const S1MapNode *inline_b[64];
} S1MapWalk;

static void s1_map_walk_init(S1MapWalk *w, const S1MapNode *ma, const S1MapNode *mb, uint8_t heap_self) {
    uint32_t fa = s1_m_flags(ma), fb = s1_m_flags(mb);
    w->ca = ma;
    w->cb = mb;
    w->stka = w->inline_a;
    w->stkb = w->inline_b;
    w->ta = 0u;
    w->tb = 0u;
    w->capa = 64u;
    w->capb = 64u;
    w->pending_va = 0;
    w->pending_vb = 0;
    w->phase = 0u;
    w->krc = (uint8_t)((fa & 1u) | ((fb & 1u) << 1));
    w->vrc = (uint8_t)(((fa >> 1) & 1u) | (((fb >> 1) & 1u) << 1));
    w->heap_self = heap_self;
}

static void s1_map_walk_push(
    const S1MapNode ***stk, size_t *top, size_t *cap,
    const S1MapNode **inl, const S1MapNode *node
) {
    if (*top == *cap) {
        size_t ncap = (*cap) * 2u;
        if (ncap > SIZE_MAX / sizeof(const S1MapNode *)) s1_oom_abort("s1_map_walk_push");
        const S1MapNode **ns;
        if (*stk == inl) {
            ns = (const S1MapNode **)malloc(ncap * sizeof(const S1MapNode *));
            if (ns == NULL) s1_oom_abort("s1_map_walk_push");
            memcpy(ns, inl, (*top) * sizeof(const S1MapNode *));
        } else {
            ns = (const S1MapNode **)realloc(*stk, ncap * sizeof(const S1MapNode *));
            if (ns == NULL) s1_oom_abort("s1_map_walk_push");
        }
        *stk = ns;
        *cap = ncap;
    }
    (*stk)[(*top)++] = node;
}

static void s1_map_walk_free(S1MapWalk *w) {
    if (w->stka != w->inline_a) free(w->stka);
    if (w->stkb != w->inline_b) free(w->stkb);
    if (w->heap_self) free(w);
}

enum {
    S1_VF_ARR = 0,
    S1_VF_PAIR_W1 = 1,
    S1_VF_BOX = 2,
    S1_VF_BOX_BIG = 3,
    S1_VF_MAP = 4
};

typedef struct S1ValFrame {
    uint8_t kind;
    uint8_t flag;
    size_t idx;
    size_t lim;
    uint64_t mask;
    const void *pa;
    const void *pb;
    S1MapWalk *walk;
} S1ValFrame;

static S1ValFrame *s1_vf_push(S1ValFrame **stk, size_t *sp, size_t *cap, S1ValFrame *inl) {
    if (*sp == *cap) {
        size_t ncap = (*cap) * 2u;
        if (ncap > SIZE_MAX / sizeof(S1ValFrame)) s1_oom_abort("s1_vf_push");
        S1ValFrame *ns;
        if (*stk == inl) {
            ns = (S1ValFrame *)malloc(ncap * sizeof(S1ValFrame));
            if (ns == NULL) s1_oom_abort("s1_vf_push");
            memcpy(ns, inl, (*sp) * sizeof(S1ValFrame));
        } else {
            ns = (S1ValFrame *)realloc(*stk, ncap * sizeof(S1ValFrame));
            if (ns == NULL) s1_oom_abort("s1_vf_push");
        }
        *stk = ns;
        *cap = ncap;
    }
    return &(*stk)[(*sp)++];
}

static int s1_val_cmp_rc(int64_t a, int64_t b, int a_rc, int b_rc) {
    if (a == b) return 0;
    if (a_rc == 0 && b_rc == 0) return s1_scalar_cmp(a, b);
    S1ValFrame inl_stk[64];
    S1ValFrame *stk = inl_stk;
    size_t sp = 0u, cap = 64u;
    S1MapWalk inl_walk;
    int inl_walk_used = 0;
    int64_t ca = a, cb = b;
    int ca_rc = a_rc, cb_rc = b_rc;
    int have_pair = 1;
    int res = 0;

    for (;;) {
        if (have_pair) {
            have_pair = 0;
            if (ca == cb) continue;
            if (ca_rc == 0 && cb_rc == 0) {
                int c = s1_scalar_cmp(ca, cb);
                if (c != 0) { res = c; goto done; }
                continue;
            }
            int abi = (ca_rc != 1) && (s1_bi_lookup(ca) != NULL);
            int bbi = (cb_rc != 1) && (s1_bi_lookup(cb) != NULL);
            if (abi || bbi) {
                int ah = !abi && (ca_rc == 1 ? (ca != 0) : (ca_rc == 0 ? 0 : s1_is_live_rt_obj(ca)));
                int bh = !bbi && (cb_rc == 1 ? (cb != 0) : (cb_rc == 0 ? 0 : s1_is_live_rt_obj(cb)));
                if (!ah && !bh) {
                    int c = s1_scalar_cmp(ca, cb);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                res = ah ? 1 : -1;
                goto done;
            }
            if (ca == 0 || cb == 0) {
                res = ca < cb ? -1 : 1;
                goto done;
            }
            int ah = (ca_rc == 1) ? 1 : ((ca_rc == 0) ? 0 : s1_is_live_rt_obj(ca));
            int bh = (cb_rc == 1) ? 1 : ((cb_rc == 0) ? 0 : s1_is_live_rt_obj(cb));
            if (!ah || !bh) {
                if (!ah && !bh) {
                    int c = s1_scalar_cmp(ca, cb);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                res = ah ? 1 : -1;
                goto done;
            }
            const S1RcHdr *ha = s1_chdr((const void *)(uintptr_t)ca);
            const S1RcHdr *hb = s1_chdr((const void *)(uintptr_t)cb);
            uint32_t ka = s1_hdr_kind(ha), kb = s1_hdr_kind(hb);
            if (ka != kb) { res = ka < kb ? -1 : 1; goto done; }
            if (ka == S1_KIND_STR) {
                uint32_t aa = s1_hdr_aux(ha), ab = s1_hdr_aux(hb);
                if (aa != ab) { res = aa < ab ? -1 : 1; goto done; }
                if (aa == 0u) {
                    int c = s1_str_cmp_fast_nonnull(
                        (const S1Str *)(uintptr_t)ca, (const S1Str *)(uintptr_t)cb);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                if (aa == S1_AUX_RAT) {
                    int c = (int)s1_rat_cmp(ca, cb);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                if (aa == S1_AUX_ISET) {
                    const S1ISet *sa = (const S1ISet *)(uintptr_t)ca;
                    const S1ISet *sb = (const S1ISet *)(uintptr_t)cb;
                    int64_t m = sa->len < sb->len ? sa->len : sb->len;
                    for (int64_t i = 0; i < m * 2; ++i) {
                        int c = s1_scalar_cmp(sa->pairs[i], sb->pairs[i]);
                        if (c != 0) { res = c; goto done; }
                    }
                    if (sa->len != sb->len) { res = sa->len < sb->len ? -1 : 1; goto done; }
                    continue;
                }
                if (aa == S1_AUX_BIGINT) {
                    const S1BigInt *bia = (const S1BigInt *)(uintptr_t)ca;
                    const S1BigInt *bib = (const S1BigInt *)(uintptr_t)cb;
                    int c;
                    if (bia->sign != bib->sign) c = bia->sign < bib->sign ? -1 : 1;
                    else if (bia->sign == 0) c = 0;
                    else {
                        int uc = s1_bi_ucmp(bia->limbs, bia->len, bib->limbs, bib->len);
                        c = bia->sign > 0 ? uc : -uc;
                    }
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                fprintf(stderr, "zed-s1-rt: unhandled S1_KIND_STR aux %u in s1_val_cmp\n", (unsigned)aa);
                fflush(stdout);
                fflush(stderr);
                abort();
            }
            if (ka == S1_KIND_ARR) {
                const S1Arr *aa = (const S1Arr *)(uintptr_t)ca;
                const S1Arr *ab = (const S1Arr *)(uintptr_t)cb;
                if (s1_arr_is_packed_f32(aa) || s1_arr_is_packed_f32(ab)) {
                    int c = s1_arr_f32_cmp_raw(aa, ab);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                if (s1_arr_is_unboxed(aa) || s1_arr_is_unboxed(ab)) {
                    int c = s1_arr_unboxed_cmp_desc_id(aa, ab, NULL, 0);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                int64_t m = aa->len < ab->len ? aa->len : ab->len;
                uint32_t erc_a = s1_arr_elem_rc(aa), erc_b = s1_arr_elem_rc(ab);
                if ((!erc_a && !erc_b) || m == 0) {
                    for (int64_t i = 0; i < m; ++i) {
                        int c = s1_scalar_cmp(s1_arr_at(aa, i), s1_arr_at(ab, i));
                        if (c != 0) { res = c; goto done; }
                    }
                    if (aa->len != ab->len) { res = aa->len < ab->len ? -1 : 1; goto done; }
                    continue;
                }
                if (erc_a != erc_b) {
                    res = erc_a ? 1 : -1;
                    goto done;
                }
                S1ValFrame *f = s1_vf_push(&stk, &sp, &cap, inl_stk);
                f->kind = S1_VF_ARR;
                f->flag = 1u;
                f->idx = 0u;
                f->lim = (size_t)m;
                f->mask = 0u;
                f->pa = aa;
                f->pb = ab;
                f->walk = NULL;
                continue;
            }
            if (ka == S1_KIND_PAIR) {
                const int64_t *pa = (const int64_t *)(uintptr_t)ca;
                const int64_t *pb = (const int64_t *)(uintptr_t)cb;
                uint32_t aux_a = s1_hdr_aux(ha), aux_b = s1_hdr_aux(hb);
                int w0_rc_a = (pa[0] != 0) && (aux_a == S1_PAIR_W0_RC || aux_a == S1_PAIR_BOTH_RC);
                int w0_rc_b = (pb[0] != 0) && (aux_b == S1_PAIR_W0_RC || aux_b == S1_PAIR_BOTH_RC);
                if (w0_rc_a != w0_rc_b) { res = w0_rc_a ? 1 : -1; goto done; }
                if (pa[0] != pb[0]) {
                    if (!w0_rc_a) {
                        int c0 = s1_scalar_cmp(pa[0], pb[0]);
                        if (c0 != 0) { res = c0; goto done; }
                    } else {
                        int w1_rc_a = (pa[1] != 0) && s1_pair_w1_is_rc(ha, pa);
                        int w1_rc_b = (pb[1] != 0) && s1_pair_w1_is_rc(hb, pb);
                        S1ValFrame *f = s1_vf_push(&stk, &sp, &cap, inl_stk);
                        f->kind = S1_VF_PAIR_W1;
                        f->flag = (uint8_t)(w1_rc_a | (w1_rc_b << 1));
                        f->idx = 0u;
                        f->lim = 0u;
                        f->mask = 0u;
                        f->pa = pa;
                        f->pb = pb;
                        f->walk = NULL;
                        ca = pa[0];
                        cb = pb[0];
                        ca_rc = 1;
                        cb_rc = 1;
                        have_pair = 1;
                        continue;
                    }
                }
                int w1_rc_a = (pa[1] != 0) && s1_pair_w1_is_rc(ha, pa);
                int w1_rc_b = (pb[1] != 0) && s1_pair_w1_is_rc(hb, pb);
                if (w1_rc_a != w1_rc_b) { res = w1_rc_a ? 1 : -1; goto done; }
                if (pa[1] != pb[1]) {
                    if (!w1_rc_a) {
                        int is_f64 = !w0_rc_a && pa[0] == S1_TAG_NA_F64
                            && s1_pair_is_tagged_union_shape(ha)
                            && s1_pair_is_tagged_union_shape(hb);
                        int c1 = is_f64 ? s1_f64_bits_cmp(pa[1], pb[1]) : s1_scalar_cmp(pa[1], pb[1]);
                        if (c1 != 0) { res = c1; goto done; }
                    } else {
                        ca = pa[1];
                        cb = pb[1];
                        ca_rc = 1;
                        cb_rc = 1;
                        have_pair = 1;
                        continue;
                    }
                }
                continue;
            }
            if (ka == S1_KIND_BOX) {
                uint32_t na = s1_hdr_aux(ha), nb = s1_hdr_aux(hb);
                if (na != nb) { res = na < nb ? -1 : 1; goto done; }
                uint64_t mask_a = s1_hdr_hi48(ha), mask_b = s1_hdr_hi48(hb);
                const int64_t *pa = (const int64_t *)(uintptr_t)ca;
                const int64_t *pb = (const int64_t *)(uintptr_t)cb;
                if (mask_a == 0u && mask_b == 0u) {
                    for (uint32_t i = 0u; i < na; ++i) {
                        int c = s1_scalar_cmp(pa[i], pb[i]);
                        if (c != 0) { res = c; goto done; }
                    }
                    continue;
                }
                S1ValFrame *f = s1_vf_push(&stk, &sp, &cap, inl_stk);
                f->kind = S1_VF_BOX;
                f->flag = 0u;
                f->idx = 0u;
                f->lim = (size_t)na;
                f->mask = mask_a;
                f->pa = pa;
                f->pb = pb;
                f->walk = NULL;
                continue;
            }
            if (ka == S1_KIND_BOX_BIG) {
                size_t nwa = (size_t)s1_hdr_hi48(ha), nwb = (size_t)s1_hdr_hi48(hb);
                if (nwa != nwb) { res = nwa < nwb ? -1 : 1; goto done; }
                S1ValFrame *f = s1_vf_push(&stk, &sp, &cap, inl_stk);
                f->kind = S1_VF_BOX_BIG;
                f->flag = 0u;
                f->idx = 0u;
                f->lim = nwa;
                f->mask = 0u;
                f->pa = (const int64_t *)(uintptr_t)ca;
                f->pb = (const int64_t *)(uintptr_t)cb;
                f->walk = NULL;
                continue;
            }
            if (ka == S1_KIND_MAP_NODE) {
                const S1MapNode *ma = (const S1MapNode *)(uintptr_t)ca;
                const S1MapNode *mb = (const S1MapNode *)(uintptr_t)cb;
                S1MapWalk *w;
                if (!inl_walk_used) {
                    w = &inl_walk;
                    inl_walk_used = 1;
                    s1_map_walk_init(w, ma, mb, 0u);
                } else {
                    w = (S1MapWalk *)malloc(sizeof(S1MapWalk));
                    if (w == NULL) s1_oom_abort("s1_val_cmp");
                    s1_map_walk_init(w, ma, mb, 1u);
                }
                S1ValFrame *f = s1_vf_push(&stk, &sp, &cap, inl_stk);
                f->kind = S1_VF_MAP;
                f->flag = 0u;
                f->idx = 0u;
                f->lim = 0u;
                f->mask = 0u;
                f->pa = NULL;
                f->pb = NULL;
                f->walk = w;
                continue;
            }
            fprintf(stderr, "zed-s1-rt: unhandled kind %u in s1_val_cmp\n", (unsigned)ka);
            fflush(stdout);
            fflush(stderr);
            abort();
        }
        if (sp == 0u) break;
        S1ValFrame *f = &stk[sp - 1u];
        if (f->kind == S1_VF_PAIR_W1) {
            const int64_t *pa = (const int64_t *)f->pa;
            const int64_t *pb = (const int64_t *)f->pb;
            uint8_t w1_fl = f->flag;
            sp -= 1u;
            if (w1_fl == 1u) { res = 1; goto done; }
            if (w1_fl == 2u) { res = -1; goto done; }
            if (pa[1] != pb[1]) {
                if (w1_fl == 0u) {
                    int c1 = s1_scalar_cmp(pa[1], pb[1]);
                    if (c1 != 0) { res = c1; goto done; }
                } else {
                    ca = pa[1];
                    cb = pb[1];
                    ca_rc = 1;
                    cb_rc = 1;
                    have_pair = 1;
                }
            }
            continue;
        }
        if (f->kind == S1_VF_ARR) {
            const S1Arr *aa = (const S1Arr *)f->pa;
            const S1Arr *ab = (const S1Arr *)f->pb;
            while (f->idx < f->lim) {
                int64_t ea = s1_arr_at(aa, (int64_t)f->idx);
                int64_t eb = s1_arr_at(ab, (int64_t)f->idx);
                f->idx += 1u;
                if (ea == eb) continue;
                ca = ea;
                cb = eb;
                ca_rc = 1;
                cb_rc = 1;
                have_pair = 1;
                break;
            }
            if (!have_pair) {
                sp -= 1u;
                if (aa->len != ab->len) { res = aa->len < ab->len ? -1 : 1; goto done; }
            }
            continue;
        }
        if (f->kind == S1_VF_BOX) {
            const int64_t *pa = (const int64_t *)f->pa;
            const int64_t *pb = (const int64_t *)f->pb;
            uint64_t mask_a = f->mask;
            uint64_t mask_b = s1_hdr_hi48(s1_chdr(pb));
            while (f->idx < f->lim) {
                size_t i = f->idx++;
                int ra = (pa[i] != 0) && i < 48u && (((mask_a >> i) & 1u) != 0u);
                int rb = (pb[i] != 0) && i < 48u && (((mask_b >> i) & 1u) != 0u);
                if (ra != rb) { res = ra ? 1 : -1; goto done; }
                if (pa[i] == pb[i]) continue;
                if (ra) {
                    ca = pa[i];
                    cb = pb[i];
                    ca_rc = 1;
                    cb_rc = 1;
                    have_pair = 1;
                    break;
                }
                int c = s1_scalar_cmp(pa[i], pb[i]);
                if (c != 0) { res = c; goto done; }
            }
            if (!have_pair) sp -= 1u;
            continue;
        }
        if (f->kind == S1_VF_BOX_BIG) {
            const int64_t *pa = (const int64_t *)f->pa;
            const int64_t *pb = (const int64_t *)f->pb;
            size_t nw = f->lim;
            const uint64_t *bma = (const uint64_t *)(pa + nw);
            const uint64_t *bmb = (const uint64_t *)(pb + nw);
            while (f->idx < nw) {
                size_t i = f->idx++;
                uint64_t bit_m = 1ULL << (i & 63u);
                int ra = (pa[i] != 0) && ((bma[i >> 6] & bit_m) != 0ULL);
                int rb = (pb[i] != 0) && ((bmb[i >> 6] & bit_m) != 0ULL);
                if (ra != rb) { res = ra ? 1 : -1; goto done; }
                if (pa[i] == pb[i]) continue;
                if (ra) {
                    ca = pa[i];
                    cb = pb[i];
                    ca_rc = 1;
                    cb_rc = 1;
                    have_pair = 1;
                    break;
                }
                int c = s1_scalar_cmp(pa[i], pb[i]);
                if (c != 0) { res = c; goto done; }
            }
            if (!have_pair) sp -= 1u;
            continue;
        }
        if (f->kind == S1_VF_MAP) {
            S1MapWalk *w = f->walk;
            for (;;) {
                if (w->phase == 1u) {
                    w->phase = 0u;
                    int64_t va = w->pending_va, vb = w->pending_vb;
                    if (w->vrc == 1u) { res = 1; goto done; }
                    if (w->vrc == 2u) { res = -1; goto done; }
                    if (va != vb) {
                        if (w->vrc == 3u) {
                            ca = va;
                            cb = vb;
                            ca_rc = 1;
                            cb_rc = 1;
                            have_pair = 1;
                            break;
                        }
                        int c = s1_scalar_cmp(va, vb);
                        if (c != 0) { res = c; goto done; }
                    }
                }
                while (w->ca != NULL) {
                    s1_map_walk_push(&w->stka, &w->ta, &w->capa, w->inline_a, w->ca);
                    w->ca = w->ca->left;
                }
                while (w->cb != NULL) {
                    s1_map_walk_push(&w->stkb, &w->tb, &w->capb, w->inline_b, w->cb);
                    w->cb = w->cb->left;
                }
                if (w->ta == 0u && w->tb == 0u) {
                    if (!w->heap_self) inl_walk_used = 0;
                    s1_map_walk_free(w);
                    sp -= 1u;
                    break;
                }
                if (w->ta == 0u) { res = -1; goto done; }
                if (w->tb == 0u) { res = 1; goto done; }
                const S1MapNode *na = w->stka[--w->ta];
                const S1MapNode *nb = w->stkb[--w->tb];
                w->ca = na->right;
                w->cb = nb->right;
                w->pending_va = na->val;
                w->pending_vb = nb->val;
                w->phase = 1u;
                if (w->krc == 1u) { res = 1; goto done; }
                if (w->krc == 2u) { res = -1; goto done; }
                if (na->key != nb->key) {
                    if (w->krc == 3u) {
                        ca = na->key;
                        cb = nb->key;
                        ca_rc = 1;
                        cb_rc = 1;
                        have_pair = 1;
                        break;
                    }
                    int c = s1_scalar_cmp(na->key, nb->key);
                    if (c != 0) { res = c; goto done; }
                }
            }
            continue;
        }
    }
done:
    for (size_t i = 0u; i < sp; ++i) {
        if (stk[i].kind == S1_VF_MAP && stk[i].walk != NULL) {
            s1_map_walk_free(stk[i].walk);
        }
    }
    if (stk != inl_stk) free(stk);
    return res;
}

static int s1_key_cmp(int64_t a, int64_t b, int64_t kkind) {
    if (kkind == -1) return s1_val_cmp_rc(a, b, 1, 1);
    if (kkind == 1) {
        const S1Str *sa = s1_as_str(a), *sb = s1_as_str(b);
        if (sa == sb) return 0;
        return s1_str_cmp_fast_nonnull(sa, sb);
    }
    if (kkind >= 2) {
        if (a == b) return 0;
        if (a == 0 || b == 0) return a < b ? -1 : 1;
        const S1RcHdr *ha = s1_chdr((const void *)(uintptr_t)a);
        uint32_t ka = s1_hdr_kind(ha);
        if (ka == S1_KIND_PAIR || ka == S1_KIND_BOX || ka == S1_KIND_BOX_BIG) return s1_val_cmp_rc(a, b, 1, 1);
        const int64_t *ta = (const int64_t *)(uintptr_t)a, *tb = (const int64_t *)(uintptr_t)b;
        for (int64_t i = 0; i < kkind; ++i) {
            int c = s1_scalar_cmp(ta[i], tb[i]);
            if (c != 0) return c;
        }
        return 0;
    }
    return s1_scalar_cmp(a, b);
}

static inline void s1_m_fix(S1MapNode *n) {
    int64_t hl = s1_m_h(n->left), hr = s1_m_h(n->right);
    n->size = (int32_t)(1 + s1_m_sz(n->left) + s1_m_sz(n->right));
    n->height = (int32_t)(1 + (hl > hr ? hl : hr));
}

/* Takes ownership of `k`, `v`, `l`, `r`. */
static S1MapNode *s1_m_make(int64_t k, int64_t v, S1MapNode *l, S1MapNode *r, uint32_t kv_rc) {
    S1MapNode *n = (S1MapNode *)s1_slab_alloc_cls(
        (uint32_t)(sizeof(S1MapNode) / 8u), s1_meta_pack(S1_KIND_MAP_NODE, kv_rc & 3u, 0u));
    n->key = k; n->val = v; n->left = l; n->right = r;
    s1_m_fix(n);
    return n;
}

/* Returns a unique (rc == 1) copy of `n`, consuming owned `n`. */
static S1MapNode *s1_m_ensure_unique(S1MapNode *n, uint32_t kv_rc) {
    if (s1_is_unique(n)) return n;
    s1_dup_elem(n->key, kv_rc & 1u);
    s1_dup_elem(n->val, (kv_rc >> 1) & 1u);
    if (n->left != NULL) s1_rc_dup((int64_t)(uintptr_t)n->left);
    if (n->right != NULL) s1_rc_dup((int64_t)(uintptr_t)n->right);
    S1MapNode *c = s1_m_make(n->key, n->val, n->left, n->right, kv_rc);
    s1_rc_drop((int64_t)(uintptr_t)n);
    return c;
}

/* Consumes unique `y` (rc == 1); rotates right in place if `y->left` is unique, else clones `y->left`. */
static S1MapNode *s1_m_rot_r_owned(S1MapNode *y, uint32_t kv_rc) {
    S1MapNode *x = s1_m_ensure_unique(y->left, kv_rc);
    y->left = x->right;
    x->right = y;
    s1_m_fix(y);
    s1_m_fix(x);
    return x;
}

static S1MapNode *s1_m_rot_l_owned(S1MapNode *x, uint32_t kv_rc) {
    S1MapNode *y = s1_m_ensure_unique(x->right, kv_rc);
    x->right = y->left;
    y->left = x;
    s1_m_fix(x);
    s1_m_fix(y);
    return y;
}

/* Rebalances unique `n` (rc == 1) in place. */
static S1MapNode *s1_m_balance_owned(S1MapNode *n, uint32_t kv_rc) {
    s1_m_fix(n);
    int64_t bf = s1_m_h(n->left) - s1_m_h(n->right);
    if (bf > 1) {
        if (s1_m_h(n->left->right) > s1_m_h(n->left->left)) {
            n->left = s1_m_rot_l_owned(s1_m_ensure_unique(n->left, kv_rc), kv_rc);
        }
        return s1_m_rot_r_owned(n, kv_rc);
    }
    if (bf < -1) {
        if (s1_m_h(n->right->left) > s1_m_h(n->right->right)) {
            n->right = s1_m_rot_r_owned(s1_m_ensure_unique(n->right, kv_rc), kv_rc);
        }
        return s1_m_rot_l_owned(n, kv_rc);
    }
    return n;
}

static inline int s1_key_cmp_fast(int64_t a, int64_t b, int64_t kkind) {
    if (__builtin_expect(kkind == 0 && g_s1_bigint_active == 0, 1)) {
        return (a > b) - (a < b);
    }
    if (kkind == 1 && g_s1_rt_strict == 0 && a != 0 && b != 0) {
        if (a == b) return 0;
        return s1_str_cmp_fast_nonnull((const S1Str *)(uintptr_t)a, (const S1Str *)(uintptr_t)b);
    }
    return s1_key_cmp(a, b, kkind);
}

S1_INLINE S1MapNode *s1_m_make_leaf(
    int64_t k,
    int64_t v,
    uint32_t kv_rc
) {
    S1MapNode *n = (S1MapNode *)s1_slab_alloc_cls(5u, s1_meta_pack(S1_KIND_MAP_NODE, kv_rc & 3u, 0u));
    n->size = 1;
    n->height = 1;
    n->key = k;
    n->val = v;
    n->left = NULL;
    n->right = NULL;
    return n;
}

/* Consumes owned `n`, owned `k`, owned `v`; reuses `rc == 1` nodes in place! */
static S1MapNode *s1_m_insert_owned(S1MapNode *n, int64_t k, int64_t v, int64_t kkind, uint32_t kv_rc) {
    if (n == NULL) return s1_m_make_leaf(k, v, kv_rc);
    int c = s1_key_cmp_fast(k, n->key, kkind);
    if (c == 0) {
        if (n->val == v) {
            s1_drop_elem(k, kv_rc & 1u);
            s1_drop_elem(v, (kv_rc >> 1) & 1u);
            return n;
        }
        S1MapNode *u = s1_m_ensure_unique(n, kv_rc);
        if ((s1_m_flags(u) & 3u) != (kv_rc & 3u)) {
            uint32_t aux = s1_hdr_aux(s1_chdr(u));
            s1_hdr(u)->meta = s1_meta_pack(S1_KIND_MAP_NODE, (aux & ~3u) | (kv_rc & 3u), 0u);
        }
        s1_drop_elem(k, kv_rc & 1u);
        s1_drop_elem(u->val, (kv_rc >> 1) & 1u);
        u->val = v;
        return u;
    }
    S1MapNode *u = s1_m_ensure_unique(n, kv_rc);
    if ((s1_m_flags(u) & 3u) != (kv_rc & 3u)) {
        uint32_t aux = s1_hdr_aux(s1_chdr(u));
        s1_hdr(u)->meta = s1_meta_pack(S1_KIND_MAP_NODE, (aux & ~3u) | (kv_rc & 3u), 0u);
    }
    if (c < 0) {
        u->left = s1_m_insert_owned(u->left, k, v, kkind, kv_rc);
    } else {
        u->right = s1_m_insert_owned(u->right, k, v, kkind, kv_rc);
    }
    return s1_m_balance_owned(u, kv_rc);
}

/* Iterative Perceus AVL insert for `g_s1_slow_flags == 0u` and `kkind == 0` (int) or `kkind == 1` (str).
 * Avoids recursion, avoids cloning on shared no-op updates, skips rebalancing on unique value updates,
 * skips redundant child RC dup/drop during shared clones, and early-exits rebalancing when height is unchanged. */
static S1MapNode *s1_m_insert_fast(S1MapNode *m, int64_t k, int64_t v, int64_t kkind, uint32_t kv_rc) {
    if (m == NULL) return s1_m_make_leaf(k, v, kv_rc);
    S1MapNode *path[64];
    uint8_t dir[64];
    int d = 0;
    int first_shared = -1;
    S1MapNode *cur = m;
    if (kkind == 0) {
        while (cur != NULL) {
            int64_t ck = cur->key;
            if (k == ck) break;
            if (__builtin_expect(d >= 64, 0)) return s1_m_insert_owned(m, k, v, kkind, kv_rc);
            if (first_shared < 0 && s1_chdr(cur)->rc != 1u) first_shared = d;
            path[d] = cur;
            if (k < ck) {
                dir[d] = 0u;
                cur = cur->left;
            } else {
                dir[d] = 1u;
                cur = cur->right;
            }
            d += 1;
        }
    } else {
        S1StrKeyPref kp = s1_str_key_pref_init((const S1Str *)(uintptr_t)k);
        while (cur != NULL) {
            int64_t ckp = cur->key;
            int c;
            if (k == ckp) {
                c = 0;
            } else {
                const S1Str *ck = ckp != 0 ? (const S1Str *)(uintptr_t)ckp : g_empty_str_ptr;
                c = s1_str_cmp_pref(&kp, ck);
            }
            if (c == 0) break;
            if (__builtin_expect(d >= 64, 0)) return s1_m_insert_owned(m, k, v, kkind, kv_rc);
            if (first_shared < 0 && s1_chdr(cur)->rc != 1u) first_shared = d;
            path[d] = cur;
            if (c < 0) {
                dir[d] = 0u;
                cur = cur->left;
            } else {
                dir[d] = 1u;
                cur = cur->right;
            }
            d += 1;
        }
    }
    uint32_t k_rc = kv_rc & 1u;
    uint32_t v_rc = (kv_rc >> 1) & 1u;
    uint64_t nmeta = s1_meta_pack(S1_KIND_MAP_NODE, kv_rc & 3u, 0u);
    if (cur != NULL) {
        if (cur->val == v) {
            if (k_rc) s1_rc_drop(k);
            if (v_rc) s1_rc_drop(v);
            return m;
        }
        if (first_shared < 0 && s1_chdr(cur)->rc == 1u) {
            if (k_rc) s1_rc_drop(k);
            if (v_rc) s1_rc_drop(cur->val);
            cur->val = v;
            return m;
        }
        int fs = (first_shared >= 0) ? first_shared : d;
        S1MapNode *nc = (S1MapNode *)s1_slab_alloc_cls(5u, nmeta);
        nc->size = cur->size;
        nc->height = cur->height;
        nc->key = cur->key;
        nc->val = v;
        nc->left = cur->left;
        nc->right = cur->right;
        if (k_rc) {
            if (nc->key != 0) s1_rc_dup(nc->key);
            s1_rc_drop(k);
        }
        if (nc->left != NULL) s1_rc_dup((int64_t)(uintptr_t)nc->left);
        if (nc->right != NULL) s1_rc_dup((int64_t)(uintptr_t)nc->right);
        S1MapNode *child = nc;
        for (int i = d - 1; i >= fs; --i) {
            S1MapNode *src = path[i];
            S1MapNode *cl = (S1MapNode *)s1_slab_alloc_cls(5u, nmeta);
            cl->size = src->size;
            cl->height = src->height;
            cl->key = src->key;
            cl->val = src->val;
            if (k_rc && cl->key != 0) s1_rc_dup(cl->key);
            if (v_rc && cl->val != 0) s1_rc_dup(cl->val);
            if (dir[i] == 0u) {
                cl->left = child;
                cl->right = src->right;
                if (cl->right != NULL) s1_rc_dup((int64_t)(uintptr_t)cl->right);
            } else {
                cl->left = src->left;
                if (cl->left != NULL) s1_rc_dup((int64_t)(uintptr_t)cl->left);
                cl->right = child;
            }
            child = cl;
        }
        S1MapNode *fnode = (fs == d) ? cur : path[fs];
        S1RcHdr *fh = s1_hdr(fnode);
        if (__builtin_expect(fh->rc != S1_RC_IMMORTAL, 1)) fh->rc -= 1u;
        if (fs == 0) return child;
        if (dir[fs - 1] == 0u) path[fs - 1]->left = child;
        else path[fs - 1]->right = child;
        return m;
    }
    S1MapNode *child = s1_m_make_leaf(k, v, kv_rc);
    for (int i = d - 1; i >= 0; --i) {
        S1MapNode *u;
        if (first_shared >= 0 && i >= first_shared) {
            S1MapNode *src = path[i];
            u = (S1MapNode *)s1_slab_alloc_cls(5u, nmeta);
            u->key = src->key;
            u->val = src->val;
            if (k_rc && u->key != 0) s1_rc_dup(u->key);
            if (v_rc && u->val != 0) s1_rc_dup(u->val);
            if (dir[i] == 0u) {
                u->left = child;
                u->right = src->right;
                if (u->right != NULL) s1_rc_dup((int64_t)(uintptr_t)u->right);
            } else {
                u->left = src->left;
                if (u->left != NULL) s1_rc_dup((int64_t)(uintptr_t)u->left);
                u->right = child;
            }
            if (i == first_shared) {
                S1RcHdr *fh = s1_hdr(src);
                if (__builtin_expect(fh->rc != S1_RC_IMMORTAL, 1)) fh->rc -= 1u;
            }
            child = s1_m_balance_owned(u, kv_rc);
        } else {
            u = path[i];
            int32_t old_h = u->height;
            if (dir[i] == 0u) u->left = child;
            else u->right = child;
            u = s1_m_balance_owned(u, kv_rc);
            if (u->height == old_h) {
                if (i == 0) return u;
                if (dir[i - 1] == 0u) path[i - 1]->left = u;
                else path[i - 1]->right = u;
                for (int j = i - 1; j >= 0; --j) path[j]->size += 1;
                return m;
            }
            child = u;
        }
    }
    return child;
}

/* Consumes owned `n`; extracts owned min key/val into `*out_k`, `*out_v`. */
static S1MapNode *s1_m_pop_min_owned(S1MapNode *n, int64_t *out_k, int64_t *out_v, uint32_t kv_rc) {
    S1MapNode *u = s1_m_ensure_unique(n, kv_rc);
    if (u->left == NULL) {
        *out_k = u->key;
        *out_v = u->val;
        S1MapNode *r = u->right;
        u->key = 0; u->val = 0; u->right = NULL;
        s1_rc_free_node_cls(u, (uint32_t)(sizeof(S1MapNode) / 8u));
        return r;
    }
    u->left = s1_m_pop_min_owned(u->left, out_k, out_v, kv_rc);
    return s1_m_balance_owned(u, kv_rc);
}

/* Consumes owned `n`; `k` is BORROWED. Reuses `rc == 1` nodes in place! */
static S1MapNode *s1_m_remove_owned(S1MapNode *n, int64_t k, int64_t kkind, uint32_t kv_rc) {
    if (n == NULL) return NULL;
    int c = s1_key_cmp_fast(k, n->key, kkind);
    if (c < 0) {
        if (n->left == NULL) return n;
        S1MapNode *u = s1_m_ensure_unique(n, kv_rc);
        u->left = s1_m_remove_owned(u->left, k, kkind, kv_rc);
        return s1_m_balance_owned(u, kv_rc);
    }
    if (c > 0) {
        if (n->right == NULL) return n;
        S1MapNode *u = s1_m_ensure_unique(n, kv_rc);
        u->right = s1_m_remove_owned(u->right, k, kkind, kv_rc);
        return s1_m_balance_owned(u, kv_rc);
    }
    S1MapNode *u = s1_m_ensure_unique(n, kv_rc);
    s1_drop_elem(u->key, kv_rc & 1u);
    s1_drop_elem(u->val, (kv_rc >> 1) & 1u);
    if (u->left == NULL) {
        S1MapNode *r = u->right;
        s1_rc_free_node_cls(u, (uint32_t)(sizeof(S1MapNode) / 8u));
        return r;
    }
    if (u->right == NULL) {
        S1MapNode *l = u->left;
        s1_rc_free_node_cls(u, (uint32_t)(sizeof(S1MapNode) / 8u));
        return l;
    }
    int64_t sk = 0, sv = 0;
    u->right = s1_m_pop_min_owned(u->right, &sk, &sv, kv_rc);
    u->key = sk;
    u->val = sv;
    return s1_m_balance_owned(u, kv_rc);
}

/* Encode `kkind` into `S1MapNode` header `hi48` (0 = scalar/infer, 1 = S1Str, 2 = structural -1, >=3 = kkind+1). */
static inline uint64_t s1_m_kkind_tag(int64_t kkind, uint32_t kv_rc) {
    if ((kv_rc & 1u) == 0u) return 0u;
    if (kkind == 1) return 1u;
    if (kkind >= 2) return (uint64_t)kkind + 1u;
    return 2u; /* -1 or 0 with k_rc==1 -> structural */
}

static inline int64_t s1_m_kkind(const S1MapNode *m) {
    if (m == NULL) return 0;
    const S1RcHdr *h = s1_chdr(m);
    uint32_t fl = s1_hdr_aux(h) & 3u;
    if ((fl & 1u) == 0u) return 0;
    uint64_t hi = s1_hdr_hi48(h);
    if (hi == 1u) return 1;
    if (hi == 2u) return -1;
    if (hi >= 3u) return (int64_t)(hi - 1u);
    if (m->key != 0 && s1_is_live_rt_obj(m->key)) {
        const S1RcHdr *kh = s1_chdr((const void *)(uintptr_t)m->key);
        if (s1_hdr_kind(kh) == S1_KIND_STR && s1_hdr_aux(kh) == 0u) return 1;
    }
    return -1;
}

int64_t s1_map_len(int64_t m_ptr) {
    if (m_ptr != 0) {
        if (s1_rt_strict_on()) {
            s1_strict_audit_ptr(m_ptr, "s1_map_len");
            const S1RcHdr *sh = s1_chdr((const void *)(uintptr_t)m_ptr);
            if (!s1_is_iset(sh) && s1_hdr_kind(sh) != S1_KIND_MAP_NODE) {
                s1_strict_trap("s1_map_len", "unexpected kind in s1_map_len", (uintptr_t)m_ptr, (uint64_t)s1_hdr_kind(sh));
            }
        }
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)m_ptr);
        if (s1_is_iset(h)) return ((const int64_t *)(uintptr_t)m_ptr)[0];
    }
    return s1_m_sz((const S1MapNode *)(uintptr_t)m_ptr);
}

static inline int64_t s1_map_set_impl(
    S1MapNode *m, int64_t k, int64_t v, int64_t kkind, uint32_t kv_rc
) {
    S1MapNode *res;
    if (__builtin_expect(g_s1_slow_flags == 0u, 1)) {
        if (__builtin_expect(kkind == -1, 0)) kv_rc |= 1u;
        if (__builtin_expect(kkind == 0 && (kv_rc & 1u) != 0u, 0)) kkind = -1;
        if (__builtin_expect(kkind >= 2 && (kv_rc & 1u) == 0u, 0)) kkind = 0;
        if (__builtin_expect(kkind == 0 || (kkind == 1 && k != 0), 1)) {
            res = s1_m_insert_fast(m, k, v, kkind, kv_rc);
        } else {
            res = s1_m_insert_owned(m, k, v, kkind, kv_rc);
        }
    } else {
        if (__builtin_expect(kkind == -1, 0)) kv_rc |= 1u;
        if (__builtin_expect(kkind == 0 && (kv_rc & 1u) != 0u, 0)) kkind = -1;
        if (__builtin_expect(kkind >= 2 && (kv_rc & 1u) == 0u, 0)) kkind = 0;
        res = s1_m_insert_owned(m, k, v, kkind, kv_rc);
    }
    if (res != NULL && (kv_rc & 1u) != 0u) {
        S1RcHdr *rh = s1_hdr(res);
        if (rh->rc != S1_RC_IMMORTAL) {
            uint64_t ktag = s1_m_kkind_tag(kkind, kv_rc);
            if (s1_hdr_hi48(rh) != ktag) {
                rh->meta = s1_meta_pack(S1_KIND_MAP_NODE, s1_hdr_aux(rh), ktag);
            }
        }
    }
    return (int64_t)(uintptr_t)res;
}

int64_t s1_map_set_rc(int64_t m_ptr, int64_t k, int64_t v, int64_t kkind, int64_t kv_rc_i) {
    S1MapNode *m = (S1MapNode *)(uintptr_t)m_ptr;
    uint32_t kv_rc = (uint32_t)(kv_rc_i & 3);
    uint32_t set_fl = (uint32_t)kv_rc_i & S1_MAP_FLAG_SET;
    if (m != NULL) {
        uint32_t maux = s1_hdr_aux(s1_chdr(m));
        if (kv_rc == 0u) kv_rc = maux & 3u;
        set_fl |= (maux & S1_MAP_FLAG_SET);
    }
    int64_t out = s1_map_set_impl(m, k, v, kkind, kv_rc);
    if (set_fl != 0u && out != 0) {
        S1RcHdr *rh = s1_hdr((void *)(uintptr_t)out);
        if (rh->rc != S1_RC_IMMORTAL && (s1_hdr_aux(rh) & S1_MAP_FLAG_SET) == 0u) {
            rh->meta = s1_meta_pack(S1_KIND_MAP_NODE, s1_hdr_aux(rh) | S1_MAP_FLAG_SET, s1_hdr_hi48(rh));
        }
    }
    return out;
}

int64_t s1_map_set(int64_t m_ptr, int64_t k, int64_t v, int64_t kkind) {
    S1MapNode *m = (S1MapNode *)(uintptr_t)m_ptr;
    uint32_t maux = m != NULL ? s1_hdr_aux(s1_chdr(m)) : 0u;
    uint32_t kv_rc = m != NULL ? (maux & 3u) : (kkind != 0 ? 1u : 0u);
    uint32_t set_fl = maux & S1_MAP_FLAG_SET;
    int64_t out = s1_map_set_impl(m, k, v, kkind, kv_rc);
    if (set_fl != 0u && out != 0) {
        S1RcHdr *rh = s1_hdr((void *)(uintptr_t)out);
        if (rh->rc != S1_RC_IMMORTAL && (s1_hdr_aux(rh) & S1_MAP_FLAG_SET) == 0u) {
            rh->meta = s1_meta_pack(S1_KIND_MAP_NODE, s1_hdr_aux(rh) | S1_MAP_FLAG_SET, s1_hdr_hi48(rh));
        }
    }
    return out;
}

int64_t s1_map_remove(int64_t m_ptr, int64_t k, int64_t kkind) {
    S1MapNode *m = (S1MapNode *)(uintptr_t)m_ptr;
    if (m == NULL) return 0;
    uint32_t maux = s1_hdr_aux(s1_chdr(m));
    uint32_t kv_rc = maux & 3u;
    uint32_t set_fl = maux & S1_MAP_FLAG_SET;
    uint64_t hi = s1_hdr_hi48(s1_chdr(m));
    if (__builtin_expect(kkind == 0 && (kv_rc & 1u) != 0u, 0)) {
        kkind = -1;
    } else if (__builtin_expect(kkind >= 2 && (kv_rc & 1u) == 0u, 0)) {
        kkind = 0;
    }
    S1MapNode *res = s1_m_remove_owned(m, k, kkind, kv_rc);
    if (res != NULL) {
        S1RcHdr *rh = s1_hdr(res);
        if (rh->rc != S1_RC_IMMORTAL) {
            uint32_t naux = s1_hdr_aux(rh) | set_fl;
            uint64_t nhi = ((kv_rc & 1u) != 0u && hi != 0u) ? hi : s1_hdr_hi48(rh);
            if (naux != s1_hdr_aux(rh) || nhi != s1_hdr_hi48(rh)) {
                rh->meta = s1_meta_pack(S1_KIND_MAP_NODE, naux, nhi);
            }
        }
    }
    return (int64_t)(uintptr_t)res;
}

static int64_t s1_iset_contains_ptr(int64_t ptr, int64_t val);

static inline const S1MapNode *s1_map_find_node(
    const S1MapNode *cur,
    int64_t k,
    int64_t kkind
) {
    if (cur == NULL) return NULL;
    if (__builtin_expect(kkind == 0 && (s1_m_flags(cur) & 1u) != 0u, 0)) {
        kkind = -1;
    } else if (__builtin_expect(kkind >= 2 && (s1_m_flags(cur) & 1u) == 0u, 0)) {
        kkind = 0;
    }
    if (__builtin_expect(kkind == 0 && g_s1_bigint_active == 0, 1)) {
        while (cur != NULL) {
            int64_t ck = cur->key;
            if (k == ck) return cur;
            cur = k < ck ? cur->left : cur->right;
        }
        return NULL;
    }
    if (kkind == 1) {
        S1StrKeyPref kp = s1_str_key_pref_init(s1_as_str(k));
        while (cur != NULL) {
            const S1Str *ck = s1_as_str(cur->key);
            int c = s1_str_cmp_pref(&kp, ck);
            if (c == 0) return cur;
            cur = c < 0 ? cur->left : cur->right;
        }
        return NULL;
    }
    while (cur != NULL) {
        int c = s1_key_cmp(k, cur->key, kkind);
        if (c == 0) return cur;
        cur = c < 0 ? cur->left : cur->right;
    }
    return NULL;
}

static S1_NOINLINE int64_t s1_map_contains_slow(int64_t m_ptr, int64_t k, int64_t kkind) {
    if (m_ptr != 0) {
        if (s1_rt_strict_on()) {
            s1_strict_audit_ptr(m_ptr, "s1_map_contains");
            const S1RcHdr *sh = s1_chdr((const void *)(uintptr_t)m_ptr);
            if (!s1_is_iset(sh) && s1_hdr_kind(sh) != S1_KIND_MAP_NODE) {
                s1_strict_trap("s1_map_contains", "unexpected kind in s1_map_contains", (uintptr_t)m_ptr, (uint64_t)s1_hdr_kind(sh));
            }
        }
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)m_ptr);
        if (s1_hdr_kind(h) == S1_KIND_STR && s1_hdr_aux(h) == 2u) {
            return s1_iset_contains_ptr(m_ptr, k);
        }
    }
    return s1_map_find_node((const S1MapNode *)(uintptr_t)m_ptr, k, kkind) != NULL ? 1 : 0;
}

int64_t s1_map_contains(int64_t m_ptr, int64_t k, int64_t kkind) {
    if (__builtin_expect(m_ptr > g_s1_fast_ptr_floor, 1)) {
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)m_ptr);
        if (__builtin_expect((h->meta & 7u) == S1_KIND_MAP_NODE, 1)) {
            const S1MapNode *cur = (const S1MapNode *)(uintptr_t)m_ptr;
            if (kkind == 0 && (h->meta & 8u) == 0u) {
                while (cur != NULL) {
                    int64_t ck = cur->key;
                    if (k == ck) return 1;
                    cur = k < ck ? cur->left : cur->right;
                }
                return 0;
            }
            if (kkind == 1 && k != 0) {
                S1StrKeyPref kp = s1_str_key_pref_init((const S1Str *)(uintptr_t)k);
                while (cur != NULL) {
                    int64_t ckp = cur->key;
                    if (k == ckp) return 1;
                    const S1Str *ck = ckp != 0 ? (const S1Str *)(uintptr_t)ckp : g_empty_str_ptr;
                    int c = s1_str_cmp_pref(&kp, ck);
                    if (c == 0) return 1;
                    cur = c < 0 ? cur->left : cur->right;
                }
                return 0;
            }
        }
    }
    if (m_ptr == 0) return 0;
    return s1_map_contains_slow(m_ptr, k, kkind);
}

static int64_t s1_m_inv_walk(const S1MapNode *n, int64_t acc, int64_t vkind, int64_t vk_rc) {
    if (n == NULL) return acc;
    acc = s1_m_inv_walk(n->left, acc, vkind, vk_rc);
    s1_dup_elem(n->val, (uint32_t)(vk_rc & 1));
    s1_dup_elem(n->key, (uint32_t)((vk_rc >> 1) & 1));
    acc = s1_map_set_rc(acc, n->val, n->key, vkind, vk_rc);
    return s1_m_inv_walk(n->right, acc, vkind, vk_rc);
}

int64_t s1_map_mark_display(int64_t m_ptr, int64_t is_int_key) {
    (void)is_int_key;
    S1MapNode *m = (S1MapNode *)(uintptr_t)m_ptr;
    if (m == NULL) return 0;
    uint32_t kv_rc = s1_m_flags(m);
    uint64_t hi = s1_hdr_hi48(s1_chdr(m));
    m = s1_m_ensure_unique(m, kv_rc);
    uint32_t extra = 8u; /* S1_MAP_FLAG_DISPLAY */
    s1_hdr(m)->meta = s1_meta_pack(S1_KIND_MAP_NODE, kv_rc | extra, hi);
    return (int64_t)(uintptr_t)m;
}

int64_t s1_map_invert(int64_t m_ptr, int64_t vkind, int64_t vk_rc) {
    const S1MapNode *src = (const S1MapNode *)(uintptr_t)m_ptr;
    uint32_t saux = src != NULL ? s1_hdr_aux(s1_chdr(src)) : 0u;
    int is_const = (src != NULL) && ((saux & S1_MAP_FLAG_CONST_CACHED) != 0u);
    if (is_const) {
        for (size_t i = 0u; i < g_inv_cache_len; ++i) {
            if (g_inv_cache[i].src == m_ptr && g_inv_cache[i].vkind == vkind && g_inv_cache[i].vk_rc == vk_rc) {
                int64_t hit = g_inv_cache[i].inv;
                if (hit != 0) s1_rc_dup(hit);
                return hit;
            }
        }
    }
    int was_disp = src != NULL && (saux & 8u) != 0u;
    int64_t inv = s1_m_inv_walk(src, 0, vkind, vk_rc);
    if (was_disp && inv != 0) inv = s1_map_mark_display(inv, 0);
    if (is_const && inv != 0) {
        if (g_inv_cache_len == g_inv_cache_cap) {
            size_t ncap = g_inv_cache_cap == 0u ? 32u : g_inv_cache_cap * 2u;
            S1InvCacheEnt *nc = (S1InvCacheEnt *)realloc(g_inv_cache, ncap * sizeof(S1InvCacheEnt));
            if (nc != NULL) { g_inv_cache = nc; g_inv_cache_cap = ncap; }
        }
        if (g_inv_cache_len < g_inv_cache_cap) {
            s1_rc_dup(inv);
            g_inv_cache[g_inv_cache_len].src = m_ptr;
            g_inv_cache[g_inv_cache_len].vkind = vkind;
            g_inv_cache[g_inv_cache_len].vk_rc = vk_rc;
            g_inv_cache[g_inv_cache_len].inv = inv;
            g_inv_cache_len += 1u;
        }
    }
    return inv;
}

static S1_NOINLINE S1Word s1_map_get_slow(
    int64_t m_ptr,
    int64_t k,
    int64_t kkind,
    int64_t nf_tag
) {
    if (m_ptr != 0) s1_strict_check_kind(m_ptr, S1_KIND_MAP_NODE, "s1_map_get");
    const S1MapNode *hit = s1_map_find_node((const S1MapNode *)(uintptr_t)m_ptr, k, kkind);
    if (hit != NULL) {
        s1_dup_elem(hit->val, (s1_m_flags(hit) >> 1) & 1u);
        S1Word w = {0, hit->val};
        return w;
    }
    S1Word w = {nf_tag, 0};
    return w;
}

static S1_NOINLINE S1Word s1_map_get_str_fast(
    const S1MapNode *cur,
    int64_t k,
    int64_t nf_tag
) {
    S1StrKeyPref kp = s1_str_key_pref_init((const S1Str *)(uintptr_t)k);
    while (cur != NULL) {
        int64_t ckp = cur->key;
        int c;
        if (k == ckp) {
            c = 0;
        } else {
            const S1Str *ck = ckp != 0 ? (const S1Str *)(uintptr_t)ckp : g_empty_str_ptr;
            c = s1_str_cmp_pref(&kp, ck);
        }
        if (c == 0) {
            int64_t v = cur->val;
            if (__builtin_expect((s1_chdr(cur)->meta & 16u) != 0u, 0)) {
                if (__builtin_expect(v != 0, 1)) {
                    S1RcHdr *vh = s1_hdr((void *)(uintptr_t)v);
                    if (__builtin_expect(vh->rc != S1_RC_IMMORTAL, 1)) vh->rc += 1u;
                }
            }
            S1Word w = {0, v};
            return w;
        }
        cur = c < 0 ? cur->left : cur->right;
    }
    S1Word w = {nf_tag, 0};
    return w;
}

S1Word s1_map_get(int64_t m_ptr, int64_t k, int64_t kkind, int64_t nf_tag) {
    if (__builtin_expect(m_ptr > g_s1_fast_ptr_floor, 1)) {
        const S1MapNode *cur = (const S1MapNode *)(uintptr_t)m_ptr;
        if (__builtin_expect(kkind == 0 && (s1_chdr(cur)->meta & 8u) == 0u, 1)) {
            while (cur != NULL) {
                int64_t ck = cur->key;
                if (k == ck) {
                    int64_t v = cur->val;
                    if (__builtin_expect((s1_chdr(cur)->meta & 16u) != 0u, 0)) {
                        if (__builtin_expect(v != 0, 1)) {
                            S1RcHdr *vh = s1_hdr((void *)(uintptr_t)v);
                            if (__builtin_expect(vh->rc != S1_RC_IMMORTAL, 1)) vh->rc += 1u;
                        }
                    }
                    S1Word w = {0, v};
                    return w;
                }
                cur = k < ck ? cur->left : cur->right;
            }
            S1Word w = {nf_tag, 0};
            return w;
        }
        if (__builtin_expect(kkind == 1 && k != 0, 1)) {
            return s1_map_get_str_fast(cur, k, nf_tag);
        }
    }
    if (m_ptr == 0) { S1Word w = {nf_tag, 0}; return w; }
    return s1_map_get_slow(m_ptr, k, kkind, nf_tag);
}

S1Word s1_map_index_get(int64_t m_ptr, int64_t k, int64_t kkind, int64_t oob_tag, int64_t nf_tag) {
    (void)oob_tag;
    return s1_map_get(m_ptr, k, kkind, nf_tag);
}

/* --- 5. CLI Arguments & POSIX Stdio / Filesystem I/O --- */
static int g_argc = 0;
static char **g_argv = NULL;
void s1_init_argv(int argc, char **argv) {
    g_argc = argc;
    g_argv = argv;
    if (g_s1_rt_strict < 0) s1_rt_strict_init_slow();
    if (!g_atexit_reg) { g_atexit_reg = 1; atexit(s1_rc_atexit); }
}

int64_t s1_argv_get(void) {
    int64_t arr = s1_arr_empty();
    for (int i = 0; i < g_argc; ++i) {
        const char *arg = g_argv[i] ? g_argv[i] : "";
        size_t len = strlen(arg);
        S1Str *s = s1_str_alloc((int64_t)len);
        if (len > 0u) {
            memcpy(s->bytes, arg, len);
            s1_str_finalize_ascii(s);
        }
        arr = s1_arr_push_rc(arr, (int64_t)(uintptr_t)s, 1);
    }
    return arr;
}

#if !defined(__wasm__) && (defined(_WIN32) || defined(__APPLE__) || defined(__linux__))
static char g_s1_self_exe_buf[4096];

static char *s1_self_exe_alloc_heap(size_t cap) {
    if (!g_atexit_reg) {
        g_atexit_reg = 1;
        atexit(s1_rc_atexit);
    }
    char *nb = (char *)realloc(g_s1_self_exe_heap, cap);
    if (nb == NULL) {
        return NULL;
    }
    g_s1_self_exe_heap = nb;
    return nb;
}
#endif

const char *s1_self_exe_path(void) {
#if defined(__wasm__)
    return "";
#elif defined(_WIN32)
    wchar_t wstk[1024];
    wchar_t *wbuf = wstk;
    DWORD wcap = (DWORD)(sizeof(wstk) / sizeof(wstk[0]));
    DWORD wlen = 0u;
    for (;;) {
        wlen = GetModuleFileNameW(NULL, wbuf, wcap);
        if (wlen == 0u) {
            if (wbuf != wstk) free(wbuf);
            return "";
        }
        if (wlen < wcap) break;
        if (wcap >= 32768u) {
            if (wbuf != wstk) free(wbuf);
            return "";
        }
        DWORD ncap = wcap * 2u;
        wchar_t *nw = (wchar_t *)malloc((size_t)ncap * sizeof(wchar_t));
        if (wbuf != wstk) free(wbuf);
        if (nw == NULL) return "";
        wbuf = nw;
        wcap = ncap;
    }
    int need = WideCharToMultiByte(CP_UTF8, 0, wbuf, (int)wlen, NULL, 0, NULL, NULL);
    if (need <= 0 || need > 65536) {
        if (wbuf != wstk) free(wbuf);
        return "";
    }
    char *dst = g_s1_self_exe_buf;
    if ((size_t)need >= sizeof(g_s1_self_exe_buf)) {
        dst = s1_self_exe_alloc_heap((size_t)need + 1u);
        if (dst == NULL) {
            if (wbuf != wstk) free(wbuf);
            return "";
        }
    }
    int wrote = WideCharToMultiByte(CP_UTF8, 0, wbuf, (int)wlen, dst, need, NULL, NULL);
    if (wbuf != wstk) free(wbuf);
    if (wrote <= 0) {
        dst[0] = '\0';
        return "";
    }
    dst[wrote] = '\0';
    return dst;
#elif defined(__APPLE__)
    uint32_t sz = (uint32_t)sizeof(g_s1_self_exe_buf);
    char *raw = g_s1_self_exe_buf;
    if (_NSGetExecutablePath(g_s1_self_exe_buf, &sz) == 0) {
        g_s1_self_exe_buf[sizeof(g_s1_self_exe_buf) - 1u] = '\0';
    } else {
        if (sz == 0u || sz > 65536u) return "";
        char *heap = s1_self_exe_alloc_heap((size_t)sz + 1u);
        if (heap == NULL) return "";
        uint32_t sz2 = sz + 1u;
        if (_NSGetExecutablePath(heap, &sz2) != 0) {
            heap[0] = '\0';
            return "";
        }
        heap[sz] = '\0';
        raw = heap;
    }
    char *canon = realpath(raw, NULL);
    if (canon != NULL) {
        size_t clen = strlen(canon);
        if (clen < sizeof(g_s1_self_exe_buf)) {
            memcpy(g_s1_self_exe_buf, canon, clen + 1u);
            free(canon);
            return g_s1_self_exe_buf;
        }
        if (clen <= 65536u) {
            char *dst = s1_self_exe_alloc_heap(clen + 1u);
            if (dst != NULL) {
                memcpy(dst, canon, clen + 1u);
                free(canon);
                return dst;
            }
        }
        free(canon);
    }
    return raw;
#elif defined(__linux__)
    ssize_t n = readlink("/proc/self/exe", g_s1_self_exe_buf, sizeof(g_s1_self_exe_buf) - 1u);
    if (n <= 0) return "";
    if ((size_t)n < sizeof(g_s1_self_exe_buf) - 1u) {
        g_s1_self_exe_buf[n] = '\0';
        return g_s1_self_exe_buf;
    }
    for (size_t cap = sizeof(g_s1_self_exe_buf) * 2u; cap <= 65536u; cap *= 2u) {
        char *heap = s1_self_exe_alloc_heap(cap);
        if (heap == NULL) return "";
        n = readlink("/proc/self/exe", heap, cap - 1u);
        if (n <= 0) {
            heap[0] = '\0';
            return "";
        }
        if ((size_t)n < cap - 1u) {
            heap[n] = '\0';
            return heap;
        }
    }
    return "";
#else
    return "";
#endif
}

static char *s1_cpath_copy(const S1Str *p, char *stk, size_t stk_cap) {
    if ((size_t)p->len < stk_cap) {
        if (p->len > 0) memcpy(stk, p->bytes, (size_t)p->len);
        stk[p->len] = '\0';
        return stk;
    }
    char *heap = (char *)malloc((size_t)p->len + 1u);
    if (heap == NULL) return NULL;
    memcpy(heap, p->bytes, (size_t)p->len);
    heap[p->len] = '\0';
    return heap;
}

static int g_s1_last_io_errno = 0;

int64_t s1_last_io_errno(void) { return (int64_t)g_s1_last_io_errno; }

static int64_t s1_write_fd(int fd, int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    if (s->len <= 0) {
        g_s1_last_io_errno = 0;
        return 0;
    }
    if (s1_os_write_all_fd(fd, s->bytes, (size_t)s->len) != 0) {
        g_s1_last_io_errno = errno;
        return -1;
    }
    g_s1_last_io_errno = 0;
    return 0;
}

int64_t s1_stdout_write(int64_t s_ptr) { return s1_write_fd(1, s_ptr); }
int64_t s1_stderr_write(int64_t s_ptr) { return s1_write_fd(2, s_ptr); }

int64_t s1_open(int64_t path_ptr, int64_t for_write) {
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) {
        g_s1_last_io_errno = ENOENT;
        return -1;
    }
    char stk[512];
    char *cpath = s1_cpath_copy(p, stk, sizeof(stk));
    if (cpath == NULL) {
        g_s1_last_io_errno = ENOMEM;
        return -1;
    }
    int fd = for_write != 0 ? s1_os_open_wo_trunc(cpath) : s1_os_open_ro(cpath);
    int err = (fd < 0) ? (errno != 0 ? errno : EIO) : 0;
    if (cpath != stk) free(cpath);
    g_s1_last_io_errno = err;
    return (int64_t)fd;
}

int64_t s1_os_mkdir(int64_t path_ptr) {
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) {
        g_s1_last_io_errno = ENOENT;
        return -1;
    }
    char stk[512];
    char *cpath = s1_cpath_copy(p, stk, sizeof(stk));
    if (cpath == NULL) {
        g_s1_last_io_errno = ENOMEM;
        return -1;
    }
#if defined(_WIN32)
    wchar_t wstk[512];
    wchar_t *wp = s1_win32_utf8_to_wide(cpath, wstk, 512u);
    int rc = (wp != NULL) ? _wmkdir(wp) : -1;
    int err = (rc == 0) ? 0 : (wp == NULL ? EINVAL : (errno != 0 ? errno : EIO));
    if (wp != NULL && wp != wstk) free(wp);
#else
    int rc = mkdir(cpath, 0755);
    int err = (rc == 0) ? 0 : (errno != 0 ? errno : EIO);
#endif
    if (cpath != stk) free(cpath);
    g_s1_last_io_errno = err;
    return rc == 0 ? 0 : -1;
}

int64_t s1_os_sleep_ms(int64_t ms) {
    if (ms <= 0) return 0;
#if defined(_WIN32)
    Sleep((DWORD)(ms > 0x7FFFFFFFLL ? 0x7FFFFFFFULL : (uint64_t)ms));
#else
    struct timespec req;
    req.tv_sec = (time_t)(ms / 1000LL);
    req.tv_nsec = (long)((ms % 1000LL) * 1000000LL);
    while (nanosleep(&req, &req) < 0 && errno == EINTR) {}
#endif
    return 0;
}

static size_t s1_find_invalid_utf8_off(const uint8_t *p, size_t n);

S1Word s1_fs_read_file(int64_t path_ptr, int64_t nf_tag, int64_t perm_tag, int64_t utf8_tag, int64_t io_tag) {
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) {
        g_s1_last_io_errno = ENOENT;
        S1Word w = {nf_tag, 0};
        return w;
    }
    char stk[512];
    char *cpath = s1_cpath_copy(p, stk, sizeof(stk));
    if (cpath == NULL) s1_oom_abort("s1_fs_read_file");
    int fd = s1_os_open_ro(cpath);
    int open_err = (fd < 0) ? errno : 0;
    if (cpath != stk) free(cpath);
    if (fd < 0) {
        int e = open_err;
        g_s1_last_io_errno = e;
        int is_nf = (e == ENOENT
#ifdef ENOTDIR
            || e == ENOTDIR
#endif
        );
        S1Word w = {is_nf ? nf_tag : ((e == EACCES || e == EPERM) ? perm_tag : io_tag), 0};
        return w;
    }
    size_t cap = 4096u, len = 0u;
    uint8_t *buf = (uint8_t *)malloc(cap);
    if (buf == NULL) { (void)s1_os_close_fd(fd); s1_oom_abort("s1_fs_read_file"); }
    for (;;) {
        if (len + 4096u > cap) {
            if (cap > SIZE_MAX / 2u) { free(buf); (void)s1_os_close_fd(fd); s1_oom_abort("s1_fs_read_file"); }
            cap *= 2u;
            uint8_t *nb = (uint8_t *)realloc(buf, cap);
            if (nb == NULL) { free(buf); (void)s1_os_close_fd(fd); s1_oom_abort("s1_fs_read_file"); }
            buf = nb;
        }
        int64_t n = s1_os_read_fd(fd, buf + len, cap - len);
        if (n < 0) {
            int e = errno;
            if (e == EINTR) continue;
            g_s1_last_io_errno = e;
            free(buf);
            (void)s1_os_close_fd(fd);
            S1Word w = {(e == EACCES || e == EPERM) ? perm_tag : io_tag, 0};
            return w;
        }
        if (n == 0) break;
        len += (size_t)n;
    }
    if (s1_os_close_fd(fd) != 0) {
        g_s1_last_io_errno = errno;
        free(buf);
        S1Word w = {io_tag, 0};
        return w;
    }
    if (len > (size_t)INT64_MAX) { free(buf); s1_oom_abort("s1_fs_read_file"); }
    int u8 = s1_valid_utf8(buf, (int64_t)len);
    if (u8 == 0) {
        g_s1_last_utf8_err_off = s1_find_invalid_utf8_off(buf, len);
        g_s1_last_io_errno = EILSEQ;
        free(buf);
        S1Word w = {utf8_tag, 0};
        return w;
    }
    S1Str *out = (u8 == 2) ? s1_str_alloc_ascii((int64_t)len) : s1_str_alloc((int64_t)len);
    if (len > 0u) memcpy(out->bytes, buf, len);
    free(buf);
    g_s1_last_io_errno = 0;
    S1Word w = {0, (int64_t)(uintptr_t)out};
    return w;
}

S1Word s1_fs_write_file(
    int64_t path_ptr,
    int64_t data_ptr,
    int64_t nf_tag,
    int64_t perm_tag,
    int64_t io_tag
) {
    const S1Str *ps = s1_as_str(path_ptr), *ds = s1_as_str(data_ptr);
    if (ps->len <= 0 || ds->len < 0 || memchr(ps->bytes, 0, (size_t)ps->len) != NULL) {
        g_s1_last_io_errno = ENOENT;
        S1Word w = {nf_tag, 0};
        return w;
    }
    char stk[512];
    char *cpath = s1_cpath_copy(ps, stk, sizeof(stk));
    if (cpath == NULL) s1_oom_abort("s1_fs_write_file");
    int fd = s1_os_open_wo_trunc(cpath);
    int open_err = (fd < 0) ? errno : 0;
    if (cpath != stk) free(cpath);
    if (fd < 0) {
        int e = open_err;
        g_s1_last_io_errno = e;
        int is_nf = (e == ENOENT
#ifdef ENOTDIR
            || e == ENOTDIR
#endif
        );
        int is_perm = (e == EACCES || e == EPERM
#ifdef EROFS
            || e == EROFS
#endif
        );
        S1Word w = {is_nf ? nf_tag : (is_perm ? perm_tag : io_tag), 0};
        return w;
    }
    int64_t wrc = ds->len > 0 ? s1_os_write_all_fd(fd, ds->bytes, (size_t)ds->len) : 0;
    int werr = wrc != 0 ? errno : 0;
    int crc = s1_os_close_fd(fd);
    int cerr = crc != 0 ? errno : 0;
    if (wrc == 0 && crc == 0) {
        g_s1_last_io_errno = 0;
        S1Word w = {0, 0};
        return w;
    }
    int e = wrc != 0 ? werr : cerr;
    g_s1_last_io_errno = e;
    int is_perm = (e == EACCES || e == EPERM
#ifdef EROFS
        || e == EROFS
#endif
    );
    S1Word w = {is_perm ? perm_tag : io_tag, 0};
    return w;
}

S1Word s1_fs_file_exists(int64_t path_ptr, int64_t perm_tag, int64_t io_tag) {
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) { S1Word w = {0, 0}; return w; }
    char stk[512];
    char *cpath = s1_cpath_copy(p, stk, sizeof(stk));
    if (cpath == NULL) s1_oom_abort("s1_fs_file_exists");
    int rc = s1_os_stat_path(cpath);
    int stat_err = (rc != 0) ? errno : 0;
    if (cpath != stk) free(cpath);
    if (rc == 0) { S1Word w = {0, 1}; return w; }
    int e = stat_err;
    if (e == ENOENT
#ifdef ENOTDIR
        || e == ENOTDIR
#endif
    ) { S1Word w = {0, 0}; return w; }
    S1Word w = {(e == EACCES || e == EPERM) ? perm_tag : io_tag, 0};
    return w;
}

/* --- 5b. Bulk C99 File I/O & 120-Bit Incremental Cache Hash Primitives (Fix #5a-shim) --- */
#define S1_FS_BULK_MAX_BYTES (256ULL * 1024ULL * 1024ULL)

static uint64_t g_s1_atomic_write_seq = 0u;

/* Reads entire file at `path_ptr` (borrowed `Utf8String`) in bulk via `fopen`/`fseek`/`fread` into an
 * owned flat scalar `[int[0..=255]]` `S1Arr` (`s1_arr_empty()` on 0-byte file, `0` on I/O error). */
int64_t s1_fs_read_file_bytes(int64_t path_ptr) {
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) {
        g_s1_last_io_errno = ENOENT;
        return 0;
    }
    char stk[512];
    char *cpath = s1_cpath_copy(p, stk, sizeof(stk));
    if (cpath == NULL) s1_oom_abort("s1_fs_read_file_bytes");
#if defined(_WIN32)
    wchar_t wstk[512];
    wchar_t *wp = s1_win32_utf8_to_wide(cpath, wstk, 512u);
    FILE *fp = (wp != NULL) ? _wfopen(wp, L"rb") : NULL;
    int open_err = (fp == NULL) ? (wp == NULL ? EINVAL : (errno != 0 ? errno : EIO)) : 0;
    if (wp != NULL && wp != wstk) free(wp);
#else
    FILE *fp = fopen(cpath, "rb");
    int open_err = (fp == NULL) ? errno : 0;
#endif
    if (cpath != stk) free(cpath);
    if (fp == NULL) {
        g_s1_last_io_errno = open_err;
        return 0;
    }
    int is_reg = 1;
#if !defined(_WIN32) && !defined(__wasm__)
    {
        struct stat st;
        if (fstat(fileno(fp), &st) == 0) {
            if (S_ISDIR(st.st_mode)) {
                (void)fclose(fp);
                g_s1_last_io_errno = EISDIR;
                return 0;
            }
            is_reg = S_ISREG(st.st_mode) ? 1 : 0;
        } else {
            is_reg = 0;
        }
    }
#endif
    uint8_t *buf = NULL;
    size_t len = 0u;
    int seek_ok = 0;
    if (is_reg && fseek(fp, 0L, SEEK_END) == 0) {
        long fsz = ftell(fp);
        if (fsz > 0L && fseek(fp, 0L, SEEK_SET) == 0) {
            if ((uint64_t)fsz > S1_FS_BULK_MAX_BYTES) {
                (void)fclose(fp);
                g_s1_last_io_errno = EFBIG;
                return 0;
            }
            seek_ok = 1;
            size_t want = (size_t)fsz;
            buf = (uint8_t *)malloc(want);
            if (buf == NULL) {
                (void)fclose(fp);
                s1_oom_abort("s1_fs_read_file_bytes");
            }
            while (len < want) {
                size_t nr = fread(buf + len, 1u, want - len, fp);
                if (nr == 0u) {
                    if (ferror(fp)) {
                        g_s1_last_io_errno = errno != 0 ? errno : EIO;
                        free(buf);
                        (void)fclose(fp);
                        return 0;
                    }
                    break;
                }
                len += nr;
            }
        } else {
            (void)fseek(fp, 0L, SEEK_SET);
        }
    }
    if (!seek_ok) {
        size_t cap = 4096u;
        buf = (uint8_t *)malloc(cap);
        if (buf == NULL) {
            (void)fclose(fp);
            s1_oom_abort("s1_fs_read_file_bytes");
        }
        for (;;) {
            if (len + 4096u > cap) {
                if (cap >= S1_FS_BULK_MAX_BYTES || cap > SIZE_MAX / 2u) {
                    free(buf);
                    (void)fclose(fp);
                    g_s1_last_io_errno = EFBIG;
                    return 0;
                }
                cap *= 2u;
                uint8_t *nb = (uint8_t *)realloc(buf, cap);
                if (nb == NULL) {
                    free(buf);
                    (void)fclose(fp);
                    s1_oom_abort("s1_fs_read_file_bytes");
                }
                buf = nb;
            }
            size_t nr = fread(buf + len, 1u, cap - len, fp);
            if (nr == 0u) {
                if (ferror(fp)) {
                    g_s1_last_io_errno = errno != 0 ? errno : EIO;
                    free(buf);
                    (void)fclose(fp);
                    return 0;
                }
                break;
            }
            len += nr;
            if ((uint64_t)len > S1_FS_BULK_MAX_BYTES) {
                free(buf);
                (void)fclose(fp);
                g_s1_last_io_errno = EFBIG;
                return 0;
            }
        }
    }
    if (fclose(fp) != 0) {
        g_s1_last_io_errno = errno != 0 ? errno : EIO;
        free(buf);
        return 0;
    }
    if (len == 0u) {
        free(buf);
        g_s1_last_io_errno = 0;
        return s1_arr_empty();
    }
    S1Arr *na = s1_arr_alloc_flat((int64_t)len, s1_arr_next_cap((int64_t)len), 0u, 0u);
    int64_t *dst = na->u.f.data;
    for (size_t i = 0u; i < len; ++i) dst[i] = (int64_t)buf[i];
    free(buf);
    g_s1_last_io_errno = 0;
    return (int64_t)(uintptr_t)na;
}

/* Atomically writes `bytes_ptr` (borrowed `[int[0..=255]]` `S1Arr` OR `Bytes`/`Utf8String` `S1Str`)
 * to `path_ptr` via sibling `<path>.tmp.<pid>.<seq>` + `fsync` + `rename` (preserving mode & symlinks).
 * Returns `0` on success, `-1` on error. */
int64_t s1_fs_write_file_atomic(int64_t path_ptr, int64_t bytes_ptr) {
    const S1Str *ps = s1_as_str(path_ptr);
    if (ps->len <= 0 || memchr(ps->bytes, 0, (size_t)ps->len) != NULL) {
        g_s1_last_io_errno = ENOENT;
        return -1;
    }
    uint8_t bstk[4096];
    const uint8_t *wbuf = NULL;
    uint8_t *heap_buf = NULL;
    size_t wlen = 0u;
    if (bytes_ptr != 0) {
        const S1RcHdr *bh = s1_chdr((const void *)(uintptr_t)bytes_ptr);
        uint32_t kind = s1_hdr_kind(bh);
        if (kind == S1_KIND_STR) {
            const S1Str *bs = (const S1Str *)(uintptr_t)bytes_ptr;
            if (bs->len < 0) { g_s1_last_io_errno = EINVAL; return -1; }
            wlen = (size_t)bs->len;
            wbuf = bs->bytes;
        } else if (kind == S1_KIND_ARR) {
            const S1Arr *ba = (const S1Arr *)(uintptr_t)bytes_ptr;
            if (ba->len < 0 || (uint64_t)ba->len > S1_FS_BULK_MAX_BYTES) {
                g_s1_last_io_errno = EFBIG;
                return -1;
            }
            wlen = (size_t)ba->len;
            if (wlen > 0u) {
                uint8_t *dst = wlen <= sizeof(bstk) ? bstk : (uint8_t *)malloc(wlen);
                if (dst == NULL) s1_oom_abort("s1_fs_write_file_atomic");
                if (dst != bstk) heap_buf = dst;
                if (s1_arr_is_flat(ba)) {
                    const int64_t *src = ba->u.f.data;
                    for (size_t i = 0u; i < wlen; ++i) dst[i] = (uint8_t)(src[i] & 0xFFLL);
                } else {
                    for (size_t i = 0u; i < wlen; ++i) dst[i] = (uint8_t)(s1_arr_at(ba, (int64_t)i) & 0xFFLL);
                }
                wbuf = dst;
            }
        } else {
            g_s1_last_io_errno = EINVAL;
            return -1;
        }
    }
    char pstk[512];
    char *cpath = s1_cpath_copy(ps, pstk, sizeof(pstk));
    if (cpath == NULL) {
        free(heap_buf);
        s1_oom_abort("s1_fs_write_file_atomic");
    }
#if !defined(_WIN32) && !defined(__wasm__)
    char *resolved_heap = NULL;
    {
        struct stat lst;
        if (lstat(cpath, &lst) == 0 && S_ISLNK(lst.st_mode)) {
            char *rp = realpath(cpath, NULL);
            if (rp != NULL) {
                resolved_heap = rp;
                if (cpath != pstk) free(cpath);
                cpath = resolved_heap;
            }
        }
    }
    int has_mode = 0;
    mode_t orig_mode = 0644;
    {
        struct stat st;
        if (stat(cpath, &st) == 0 && S_ISREG(st.st_mode)) {
            has_mode = 1;
            orig_mode = st.st_mode & 07777;
        }
    }
#endif
    size_t plen = strlen(cpath);
    char tstk[576];
    size_t tcap = plen + 64u;
    char *tpath = tcap <= sizeof(tstk) ? tstk : (char *)malloc(tcap);
    if (tpath == NULL) {
        if (cpath != pstk) free(cpath);
        free(heap_buf);
        s1_oom_abort("s1_fs_write_file_atomic");
    }
#if defined(_WIN32)
    unsigned long long pid_u = (unsigned long long)GetCurrentProcessId();
#elif defined(__wasm__)
    unsigned long long pid_u = 1ULL;
#else
    unsigned long long pid_u = (unsigned long long)getpid();
#endif
    uint64_t seq = ++g_s1_atomic_write_seq;
    (void)snprintf(tpath, tcap, "%s.tmp.%llu.%llu", cpath, pid_u, (unsigned long long)seq);
#if defined(_WIN32)
    wchar_t wtstk[576];
    wchar_t *wtpath = s1_win32_utf8_to_wide(tpath, wtstk, 576u);
    FILE *fp = (wtpath != NULL) ? _wfopen(wtpath, L"wb") : NULL;
    if (fp == NULL) {
        g_s1_last_io_errno = (wtpath == NULL) ? EINVAL : (errno != 0 ? errno : EIO);
        if (wtpath != NULL && wtpath != wtstk) free(wtpath);
        if (tpath != tstk) free(tpath);
        if (cpath != pstk) free(cpath);
        free(heap_buf);
        return -1;
    }
    int wrote_ok = (wlen == 0u) || (fwrite(wbuf, 1u, wlen, fp) == wlen);
    if (wrote_ok) (void)fflush(fp);
    int werr = wrote_ok ? 0 : (errno != 0 ? errno : EIO);
    int closed_ok = (fclose(fp) == 0);
    int cerr = closed_ok ? 0 : (errno != 0 ? errno : EIO);
    if (wtpath != NULL && wtpath != wtstk) free(wtpath);
#else
    int flags = O_WRONLY | O_CREAT | O_EXCL;
#ifdef O_CLOEXEC
    flags |= O_CLOEXEC;
#endif
    int fd = open(tpath, flags, has_mode ? (orig_mode & 0600) : 0644);
    if (fd < 0) {
        g_s1_last_io_errno = errno != 0 ? errno : EIO;
        if (tpath != tstk) free(tpath);
        if (cpath != pstk) free(cpath);
        free(heap_buf);
        return -1;
    }
    int chmod_ok = (!has_mode) || (fchmod(fd, orig_mode) == 0);
    int cherr = chmod_ok ? 0 : (errno != 0 ? errno : EIO);
    int wrote_ok = chmod_ok && ((wlen == 0u) || (s1_os_write_all_fd(fd, wbuf, wlen) == 0));
    int werr = !chmod_ok ? cherr : (wrote_ok ? 0 : (errno != 0 ? errno : EIO));
    if (wrote_ok) {
        if (fsync(fd) != 0 && errno != EINVAL && errno != EROFS) {
            wrote_ok = 0;
            werr = errno != 0 ? errno : EIO;
        }
    }
    int closed_ok = (s1_os_close_fd(fd) == 0);
    int cerr = closed_ok ? 0 : (errno != 0 ? errno : EIO);
#endif
    free(heap_buf);
    int ok = 0;
    int ferr = 0;
    if (wrote_ok && closed_ok) {
        if (rename(tpath, cpath) == 0) {
            ok = 1;
        } else {
            ferr = errno != 0 ? errno : EIO;
            (void)remove(tpath);
        }
    } else {
        ferr = !wrote_ok ? werr : cerr;
        (void)remove(tpath);
    }
    if (tpath != tstk) free(tpath);
    if (cpath != pstk) free(cpath);
    g_s1_last_io_errno = ok ? 0 : ferr;
    return ok ? 0 : -1;
}

/* Bit-exact C99 implementation of `stage1_driver.s1_incr_cache_io::h120` dual-lane 60-bit mixer. */
S1_INLINE void s1_h120_step_u64(uint64_t *h0p, uint64_t *h1p, uint64_t x) {
    const uint64_t M30 = 1073741823ULL;
    const uint64_t M60 = 1152921504606846975ULL;
    const uint64_t M4  = 15ULL;
    uint64_t x0 = x & M30;
    uint64_t x1 = (x >> 30) & M30;
    uint64_t x2 = (x >> 60) & M4;
    uint64_t v  = x0 | (x1 << 30);
    uint64_t a  = (*h0p ^ v) ^ (x2 << 53);
    uint64_t t0 = ((a & M30) * 2654435761ULL + ((a >> 30) & M30) * 2246822519ULL + x2 + 3266489917ULL) & M60;
    uint64_t n0 = t0 ^ (t0 >> 29);
    uint64_t b  = (*h1p ^ v) ^ ((n0 & M30) << 27);
    uint64_t t1 = ((b & M30) * 374761393ULL + ((b >> 30) & M30) * 668265263ULL + x2 + 1442695041ULL) & M60;
    uint64_t n1 = t1 ^ (t1 >> 31);
    *h0p = n0 ^ (n1 >> 17);
    *h1p = n1 ^ (n0 >> 19);
}

static void s1_h120_mix_obj_range(
    uint64_t *h0p,
    uint64_t *h1p,
    int64_t obj_ptr,
    int64_t start,
    int64_t end
) {
    if (obj_ptr == 0) return;
    start = s1_idx_clamp_i64(start);
    end = s1_idx_clamp_i64(end);
    const S1RcHdr *bh = s1_chdr((const void *)(uintptr_t)obj_ptr);
    uint32_t kind = s1_hdr_kind(bh);
    uint64_t h0 = *h0p;
    uint64_t h1 = *h1p;
    if (kind == S1_KIND_STR) {
        const S1Str *bs = (const S1Str *)(uintptr_t)obj_ptr;
        int64_t lo = start < 0 ? 0 : start;
        int64_t hi = end > bs->len ? bs->len : end;
        const uint8_t *p = bs->bytes;
        for (int64_t i = lo; i < hi; ++i) s1_h120_step_u64(&h0, &h1, (uint64_t)p[i]);
    } else if (kind == S1_KIND_ARR) {
        const S1Arr *ba = (const S1Arr *)(uintptr_t)obj_ptr;
        int64_t lo = start < 0 ? 0 : start;
        int64_t hi = end > ba->len ? ba->len : end;
        if ((bh->meta & S1_ARR_META_FLAT) != 0u) {
            const int64_t *d = ba->u.f.data;
            for (int64_t i = lo; i < hi; ++i) s1_h120_step_u64(&h0, &h1, (uint64_t)d[i]);
        } else {
            for (int64_t i = lo; i < hi; ++i) s1_h120_step_u64(&h0, &h1, (uint64_t)s1_arr_at(ba, i));
        }
    }
    *h0p = h0;
    *h1p = h1;
}

/* Bulk 120-bit hash over `[start..end)` of `bytes_ptr` (`S1Arr` `[int]` or `S1Str` `Bytes`/`Utf8String`),
 * returning updated two 60-bit halves `(h0, h1)` in `S1Word`. */
S1Word s1_hash_bytes_120_range(int64_t h0_in, int64_t h1_in, int64_t bytes_ptr, int64_t start, int64_t end) {
    uint64_t h0 = (uint64_t)h0_in;
    uint64_t h1 = (uint64_t)h1_in;
    s1_h120_mix_obj_range(&h0, &h1, bytes_ptr, start, end);
    S1Word w = {(int64_t)h0, (int64_t)h1};
    return w;
}

/* Bulk 120-bit hash over all bytes of `bytes_ptr` (matching `h120_mix_bytes(h120_init(), bs, 0, bs.len)`),
 * returning `(h0, h1)` in `S1Word` (`rax = h0`, `rdx = h1`). */
S1Word s1_hash_bytes_120(int64_t bytes_ptr) {
    uint64_t h0 = 721853492107634219ULL;
    uint64_t h1 = 419283746501928371ULL;
    s1_h120_mix_obj_range(&h0, &h1, bytes_ptr, 0, INT64_MAX);
    S1Word w = {(int64_t)h0, (int64_t)h1};
    return w;
}

/* Single-word `h0` (low 60-bit lane) helper for 1-word `@foreign("c", ...)` callers. */
int64_t s1_hash_bytes_120_lo(int64_t bytes_ptr) {
    return s1_hash_bytes_120(bytes_ptr).tag;
}

/* Single-word `h1` (high 60-bit lane) helper for 1-word `@foreign("c", ...)` callers. */
int64_t s1_hash_bytes_120_hi(int64_t bytes_ptr) {
    return s1_hash_bytes_120(bytes_ptr).val;
}

/* Returns an owned 30-character lowercase hex `Utf8String` matching `h120_to_hex(s1_hash_bytes_120(bs))`. */
int64_t s1_hash_bytes_120_hex(int64_t bytes_ptr) {
    static const char hex[] = "0123456789abcdef";
    S1Word hw = s1_hash_bytes_120(bytes_ptr);
    uint64_t h0 = (uint64_t)hw.tag;
    uint64_t h1 = (uint64_t)hw.val;
    S1Str *out = s1_str_alloc_ascii(30);
    for (int k = 0; k < 15; ++k) {
        out->bytes[k] = (uint8_t)hex[(h0 >> ((14 - k) * 4)) & 15u];
        out->bytes[15 + k] = (uint8_t)hex[(h1 >> ((14 - k) * 4)) & 15u];
    }
    return (int64_t)(uintptr_t)out;
}

/* --- 6. Full-Surface Runtime Helpers (stdin, case, pow, join, bytes, contains, clock) --- */
/* Full Unicode 17.0 case-mapping tables (C22) with O(log N) binary search and ASCII fast path. */
typedef struct { uint32_t lo, hi; uint8_t step; int32_t delta; } S1UcCaseRun;
typedef struct { uint32_t cp; uint16_t out[3]; uint8_t len; } S1UcCaseMulti;
static const S1UcCaseRun g_s1_uc_lower_runs[184] = {
    {0xC0u,0xD6u,1u,32},{0xD8u,0xDEu,1u,32},{0x100u,0x12Eu,2u,1},{0x132u,0x136u,2u,1},
    {0x139u,0x147u,2u,1},{0x14Au,0x176u,2u,1},{0x178u,0x178u,1u,-121},{0x179u,0x17Du,2u,1},
    {0x181u,0x181u,1u,210},{0x182u,0x184u,2u,1},{0x186u,0x186u,1u,206},{0x187u,0x187u,1u,1},
    {0x189u,0x18Au,1u,205},{0x18Bu,0x18Bu,1u,1},{0x18Eu,0x18Eu,1u,79},{0x18Fu,0x18Fu,1u,202},
    {0x190u,0x190u,1u,203},{0x191u,0x191u,1u,1},{0x193u,0x193u,1u,205},{0x194u,0x194u,1u,207},
    {0x196u,0x196u,1u,211},{0x197u,0x197u,1u,209},{0x198u,0x198u,1u,1},{0x19Cu,0x19Cu,1u,211},
    {0x19Du,0x19Du,1u,213},{0x19Fu,0x19Fu,1u,214},{0x1A0u,0x1A4u,2u,1},{0x1A6u,0x1A6u,1u,218},
    {0x1A7u,0x1A7u,1u,1},{0x1A9u,0x1A9u,1u,218},{0x1ACu,0x1ACu,1u,1},{0x1AEu,0x1AEu,1u,218},
    {0x1AFu,0x1AFu,1u,1},{0x1B1u,0x1B2u,1u,217},{0x1B3u,0x1B5u,2u,1},{0x1B7u,0x1B7u,1u,219},
    {0x1B8u,0x1B8u,1u,1},{0x1BCu,0x1BCu,1u,1},{0x1C4u,0x1C4u,1u,2},{0x1C5u,0x1C5u,1u,1},
    {0x1C7u,0x1C7u,1u,2},{0x1C8u,0x1C8u,1u,1},{0x1CAu,0x1CAu,1u,2},{0x1CBu,0x1DBu,2u,1},
    {0x1DEu,0x1EEu,2u,1},{0x1F1u,0x1F1u,1u,2},{0x1F2u,0x1F4u,2u,1},{0x1F6u,0x1F6u,1u,-97},
    {0x1F7u,0x1F7u,1u,-56},{0x1F8u,0x21Eu,2u,1},{0x220u,0x220u,1u,-130},{0x222u,0x232u,2u,1},
    {0x23Au,0x23Au,1u,10795},{0x23Bu,0x23Bu,1u,1},{0x23Du,0x23Du,1u,-163},{0x23Eu,0x23Eu,1u,10792},
    {0x241u,0x241u,1u,1},{0x243u,0x243u,1u,-195},{0x244u,0x244u,1u,69},{0x245u,0x245u,1u,71},
    {0x246u,0x24Eu,2u,1},{0x370u,0x372u,2u,1},{0x376u,0x376u,1u,1},{0x37Fu,0x37Fu,1u,116},
    {0x386u,0x386u,1u,38},{0x388u,0x38Au,1u,37},{0x38Cu,0x38Cu,1u,64},{0x38Eu,0x38Fu,1u,63},
    {0x391u,0x3A1u,1u,32},{0x3A3u,0x3ABu,1u,32},{0x3CFu,0x3CFu,1u,8},{0x3D8u,0x3EEu,2u,1},
    {0x3F4u,0x3F4u,1u,-60},{0x3F7u,0x3F7u,1u,1},{0x3F9u,0x3F9u,1u,-7},{0x3FAu,0x3FAu,1u,1},
    {0x3FDu,0x3FFu,1u,-130},{0x400u,0x40Fu,1u,80},{0x410u,0x42Fu,1u,32},{0x460u,0x480u,2u,1},
    {0x48Au,0x4BEu,2u,1},{0x4C0u,0x4C0u,1u,15},{0x4C1u,0x4CDu,2u,1},{0x4D0u,0x52Eu,2u,1},
    {0x531u,0x556u,1u,48},{0x10A0u,0x10C5u,1u,7264},{0x10C7u,0x10C7u,1u,7264},{0x10CDu,0x10CDu,1u,7264},
    {0x13A0u,0x13EFu,1u,38864},{0x13F0u,0x13F5u,1u,8},{0x1C89u,0x1C89u,1u,1},{0x1C90u,0x1CBAu,1u,-3008},
    {0x1CBDu,0x1CBFu,1u,-3008},{0x1E00u,0x1E94u,2u,1},{0x1E9Eu,0x1E9Eu,1u,-7615},{0x1EA0u,0x1EFEu,2u,1},
    {0x1F08u,0x1F0Fu,1u,-8},{0x1F18u,0x1F1Du,1u,-8},{0x1F28u,0x1F2Fu,1u,-8},{0x1F38u,0x1F3Fu,1u,-8},
    {0x1F48u,0x1F4Du,1u,-8},{0x1F59u,0x1F5Fu,2u,-8},{0x1F68u,0x1F6Fu,1u,-8},{0x1F88u,0x1F8Fu,1u,-8},
    {0x1F98u,0x1F9Fu,1u,-8},{0x1FA8u,0x1FAFu,1u,-8},{0x1FB8u,0x1FB9u,1u,-8},{0x1FBAu,0x1FBBu,1u,-74},
    {0x1FBCu,0x1FBCu,1u,-9},{0x1FC8u,0x1FCBu,1u,-86},{0x1FCCu,0x1FCCu,1u,-9},{0x1FD8u,0x1FD9u,1u,-8},
    {0x1FDAu,0x1FDBu,1u,-100},{0x1FE8u,0x1FE9u,1u,-8},{0x1FEAu,0x1FEBu,1u,-112},{0x1FECu,0x1FECu,1u,-7},
    {0x1FF8u,0x1FF9u,1u,-128},{0x1FFAu,0x1FFBu,1u,-126},{0x1FFCu,0x1FFCu,1u,-9},{0x2126u,0x2126u,1u,-7517},
    {0x212Au,0x212Au,1u,-8383},{0x212Bu,0x212Bu,1u,-8262},{0x2132u,0x2132u,1u,28},{0x2160u,0x216Fu,1u,16},
    {0x2183u,0x2183u,1u,1},{0x24B6u,0x24CFu,1u,26},{0x2C00u,0x2C2Fu,1u,48},{0x2C60u,0x2C60u,1u,1},
    {0x2C62u,0x2C62u,1u,-10743},{0x2C63u,0x2C63u,1u,-3814},{0x2C64u,0x2C64u,1u,-10727},{0x2C67u,0x2C6Bu,2u,1},
    {0x2C6Du,0x2C6Du,1u,-10780},{0x2C6Eu,0x2C6Eu,1u,-10749},{0x2C6Fu,0x2C6Fu,1u,-10783},{0x2C70u,0x2C70u,1u,-10782},
    {0x2C72u,0x2C72u,1u,1},{0x2C75u,0x2C75u,1u,1},{0x2C7Eu,0x2C7Fu,1u,-10815},{0x2C80u,0x2CE2u,2u,1},
    {0x2CEBu,0x2CEDu,2u,1},{0x2CF2u,0x2CF2u,1u,1},{0xA640u,0xA66Cu,2u,1},{0xA680u,0xA69Au,2u,1},
    {0xA722u,0xA72Eu,2u,1},{0xA732u,0xA76Eu,2u,1},{0xA779u,0xA77Bu,2u,1},{0xA77Du,0xA77Du,1u,-35332},
    {0xA77Eu,0xA786u,2u,1},{0xA78Bu,0xA78Bu,1u,1},{0xA78Du,0xA78Du,1u,-42280},{0xA790u,0xA792u,2u,1},
    {0xA796u,0xA7A8u,2u,1},{0xA7AAu,0xA7AAu,1u,-42308},{0xA7ABu,0xA7ABu,1u,-42319},{0xA7ACu,0xA7ACu,1u,-42315},
    {0xA7ADu,0xA7ADu,1u,-42305},{0xA7AEu,0xA7AEu,1u,-42308},{0xA7B0u,0xA7B0u,1u,-42258},{0xA7B1u,0xA7B1u,1u,-42282},
    {0xA7B2u,0xA7B2u,1u,-42261},{0xA7B3u,0xA7B3u,1u,928},{0xA7B4u,0xA7C2u,2u,1},{0xA7C4u,0xA7C4u,1u,-48},
    {0xA7C5u,0xA7C5u,1u,-42307},{0xA7C6u,0xA7C6u,1u,-35384},{0xA7C7u,0xA7C9u,2u,1},{0xA7CBu,0xA7CBu,1u,-42343},
    {0xA7CCu,0xA7DAu,2u,1},{0xA7DCu,0xA7DCu,1u,-42561},{0xA7F5u,0xA7F5u,1u,1},{0xFF21u,0xFF3Au,1u,32},
    {0x10400u,0x10427u,1u,40},{0x104B0u,0x104D3u,1u,40},{0x10570u,0x1057Au,1u,39},{0x1057Cu,0x1058Au,1u,39},
    {0x1058Cu,0x10592u,1u,39},{0x10594u,0x10595u,1u,39},{0x10C80u,0x10CB2u,1u,64},{0x10D50u,0x10D65u,1u,32},
    {0x118A0u,0x118BFu,1u,32},{0x16E40u,0x16E5Fu,1u,32},{0x16EA0u,0x16EB8u,1u,27},{0x1E900u,0x1E921u,1u,34},
};
static const S1UcCaseRun g_s1_uc_upper_runs[197] = {
    {0xB5u,0xB5u,1u,743},{0xE0u,0xF6u,1u,-32},{0xF8u,0xFEu,1u,-32},{0xFFu,0xFFu,1u,121},
    {0x101u,0x12Fu,2u,-1},{0x131u,0x131u,1u,-232},{0x133u,0x137u,2u,-1},{0x13Au,0x148u,2u,-1},
    {0x14Bu,0x177u,2u,-1},{0x17Au,0x17Eu,2u,-1},{0x17Fu,0x17Fu,1u,-300},{0x180u,0x180u,1u,195},
    {0x183u,0x185u,2u,-1},{0x188u,0x188u,1u,-1},{0x18Cu,0x18Cu,1u,-1},{0x192u,0x192u,1u,-1},
    {0x195u,0x195u,1u,97},{0x199u,0x199u,1u,-1},{0x19Au,0x19Au,1u,163},{0x19Bu,0x19Bu,1u,42561},
    {0x19Eu,0x19Eu,1u,130},{0x1A1u,0x1A5u,2u,-1},{0x1A8u,0x1A8u,1u,-1},{0x1ADu,0x1ADu,1u,-1},
    {0x1B0u,0x1B0u,1u,-1},{0x1B4u,0x1B6u,2u,-1},{0x1B9u,0x1B9u,1u,-1},{0x1BDu,0x1BDu,1u,-1},
    {0x1BFu,0x1BFu,1u,56},{0x1C5u,0x1C5u,1u,-1},{0x1C6u,0x1C6u,1u,-2},{0x1C8u,0x1C8u,1u,-1},
    {0x1C9u,0x1C9u,1u,-2},{0x1CBu,0x1CBu,1u,-1},{0x1CCu,0x1CCu,1u,-2},{0x1CEu,0x1DCu,2u,-1},
    {0x1DDu,0x1DDu,1u,-79},{0x1DFu,0x1EFu,2u,-1},{0x1F2u,0x1F2u,1u,-1},{0x1F3u,0x1F3u,1u,-2},
    {0x1F5u,0x1F5u,1u,-1},{0x1F9u,0x21Fu,2u,-1},{0x223u,0x233u,2u,-1},{0x23Cu,0x23Cu,1u,-1},
    {0x23Fu,0x240u,1u,10815},{0x242u,0x242u,1u,-1},{0x247u,0x24Fu,2u,-1},{0x250u,0x250u,1u,10783},
    {0x251u,0x251u,1u,10780},{0x252u,0x252u,1u,10782},{0x253u,0x253u,1u,-210},{0x254u,0x254u,1u,-206},
    {0x256u,0x257u,1u,-205},{0x259u,0x259u,1u,-202},{0x25Bu,0x25Bu,1u,-203},{0x25Cu,0x25Cu,1u,42319},
    {0x260u,0x260u,1u,-205},{0x261u,0x261u,1u,42315},{0x263u,0x263u,1u,-207},{0x264u,0x264u,1u,42343},
    {0x265u,0x265u,1u,42280},{0x266u,0x266u,1u,42308},{0x268u,0x268u,1u,-209},{0x269u,0x269u,1u,-211},
    {0x26Au,0x26Au,1u,42308},{0x26Bu,0x26Bu,1u,10743},{0x26Cu,0x26Cu,1u,42305},{0x26Fu,0x26Fu,1u,-211},
    {0x271u,0x271u,1u,10749},{0x272u,0x272u,1u,-213},{0x275u,0x275u,1u,-214},{0x27Du,0x27Du,1u,10727},
    {0x280u,0x280u,1u,-218},{0x282u,0x282u,1u,42307},{0x283u,0x283u,1u,-218},{0x287u,0x287u,1u,42282},
    {0x288u,0x288u,1u,-218},{0x289u,0x289u,1u,-69},{0x28Au,0x28Bu,1u,-217},{0x28Cu,0x28Cu,1u,-71},
    {0x292u,0x292u,1u,-219},{0x29Du,0x29Du,1u,42261},{0x29Eu,0x29Eu,1u,42258},{0x345u,0x345u,1u,84},
    {0x371u,0x373u,2u,-1},{0x377u,0x377u,1u,-1},{0x37Bu,0x37Du,1u,130},{0x3ACu,0x3ACu,1u,-38},
    {0x3ADu,0x3AFu,1u,-37},{0x3B1u,0x3C1u,1u,-32},{0x3C2u,0x3C2u,1u,-31},{0x3C3u,0x3CBu,1u,-32},
    {0x3CCu,0x3CCu,1u,-64},{0x3CDu,0x3CEu,1u,-63},{0x3D0u,0x3D0u,1u,-62},{0x3D1u,0x3D1u,1u,-57},
    {0x3D5u,0x3D5u,1u,-47},{0x3D6u,0x3D6u,1u,-54},{0x3D7u,0x3D7u,1u,-8},{0x3D9u,0x3EFu,2u,-1},
    {0x3F0u,0x3F0u,1u,-86},{0x3F1u,0x3F1u,1u,-80},{0x3F2u,0x3F2u,1u,7},{0x3F3u,0x3F3u,1u,-116},
    {0x3F5u,0x3F5u,1u,-96},{0x3F8u,0x3F8u,1u,-1},{0x3FBu,0x3FBu,1u,-1},{0x430u,0x44Fu,1u,-32},
    {0x450u,0x45Fu,1u,-80},{0x461u,0x481u,2u,-1},{0x48Bu,0x4BFu,2u,-1},{0x4C2u,0x4CEu,2u,-1},
    {0x4CFu,0x4CFu,1u,-15},{0x4D1u,0x52Fu,2u,-1},{0x561u,0x586u,1u,-48},{0x10D0u,0x10FAu,1u,3008},
    {0x10FDu,0x10FFu,1u,3008},{0x13F8u,0x13FDu,1u,-8},{0x1C80u,0x1C80u,1u,-6254},{0x1C81u,0x1C81u,1u,-6253},
    {0x1C82u,0x1C82u,1u,-6244},{0x1C83u,0x1C84u,1u,-6242},{0x1C85u,0x1C85u,1u,-6243},{0x1C86u,0x1C86u,1u,-6236},
    {0x1C87u,0x1C87u,1u,-6181},{0x1C88u,0x1C88u,1u,35266},{0x1C8Au,0x1C8Au,1u,-1},{0x1D79u,0x1D79u,1u,35332},
    {0x1D7Du,0x1D7Du,1u,3814},{0x1D8Eu,0x1D8Eu,1u,35384},{0x1E01u,0x1E95u,2u,-1},{0x1E9Bu,0x1E9Bu,1u,-59},
    {0x1EA1u,0x1EFFu,2u,-1},{0x1F00u,0x1F07u,1u,8},{0x1F10u,0x1F15u,1u,8},{0x1F20u,0x1F27u,1u,8},
    {0x1F30u,0x1F37u,1u,8},{0x1F40u,0x1F45u,1u,8},{0x1F51u,0x1F57u,2u,8},{0x1F60u,0x1F67u,1u,8},
    {0x1F70u,0x1F71u,1u,74},{0x1F72u,0x1F75u,1u,86},{0x1F76u,0x1F77u,1u,100},{0x1F78u,0x1F79u,1u,128},
    {0x1F7Au,0x1F7Bu,1u,112},{0x1F7Cu,0x1F7Du,1u,126},{0x1FB0u,0x1FB1u,1u,8},{0x1FBEu,0x1FBEu,1u,-7205},
    {0x1FD0u,0x1FD1u,1u,8},{0x1FE0u,0x1FE1u,1u,8},{0x1FE5u,0x1FE5u,1u,7},{0x214Eu,0x214Eu,1u,-28},
    {0x2170u,0x217Fu,1u,-16},{0x2184u,0x2184u,1u,-1},{0x24D0u,0x24E9u,1u,-26},{0x2C30u,0x2C5Fu,1u,-48},
    {0x2C61u,0x2C61u,1u,-1},{0x2C65u,0x2C65u,1u,-10795},{0x2C66u,0x2C66u,1u,-10792},{0x2C68u,0x2C6Cu,2u,-1},
    {0x2C73u,0x2C73u,1u,-1},{0x2C76u,0x2C76u,1u,-1},{0x2C81u,0x2CE3u,2u,-1},{0x2CECu,0x2CEEu,2u,-1},
    {0x2CF3u,0x2CF3u,1u,-1},{0x2D00u,0x2D25u,1u,-7264},{0x2D27u,0x2D27u,1u,-7264},{0x2D2Du,0x2D2Du,1u,-7264},
    {0xA641u,0xA66Du,2u,-1},{0xA681u,0xA69Bu,2u,-1},{0xA723u,0xA72Fu,2u,-1},{0xA733u,0xA76Fu,2u,-1},
    {0xA77Au,0xA77Cu,2u,-1},{0xA77Fu,0xA787u,2u,-1},{0xA78Cu,0xA78Cu,1u,-1},{0xA791u,0xA793u,2u,-1},
    {0xA794u,0xA794u,1u,48},{0xA797u,0xA7A9u,2u,-1},{0xA7B5u,0xA7C3u,2u,-1},{0xA7C8u,0xA7CAu,2u,-1},
    {0xA7CDu,0xA7DBu,2u,-1},{0xA7F6u,0xA7F6u,1u,-1},{0xAB53u,0xAB53u,1u,-928},{0xAB70u,0xABBFu,1u,-38864},
    {0xFF41u,0xFF5Au,1u,-32},{0x10428u,0x1044Fu,1u,-40},{0x104D8u,0x104FBu,1u,-40},{0x10597u,0x105A1u,1u,-39},
    {0x105A3u,0x105B1u,1u,-39},{0x105B3u,0x105B9u,1u,-39},{0x105BBu,0x105BCu,1u,-39},{0x10CC0u,0x10CF2u,1u,-64},
    {0x10D70u,0x10D85u,1u,-32},{0x118C0u,0x118DFu,1u,-32},{0x16E60u,0x16E7Fu,1u,-32},{0x16EBBu,0x16ED3u,1u,-27},
    {0x1E922u,0x1E943u,1u,-34},
};
static const S1UcCaseMulti g_s1_uc_upper_multi[102] = {
    {0xDFu,{83u,83u,0u},2u},{0x149u,{700u,78u,0u},2u},{0x1F0u,{74u,780u,0u},2u},
    {0x390u,{921u,776u,769u},3u},{0x3B0u,{933u,776u,769u},3u},{0x587u,{1333u,1362u,0u},2u},
    {0x1E96u,{72u,817u,0u},2u},{0x1E97u,{84u,776u,0u},2u},{0x1E98u,{87u,778u,0u},2u},
    {0x1E99u,{89u,778u,0u},2u},{0x1E9Au,{65u,702u,0u},2u},{0x1F50u,{933u,787u,0u},2u},
    {0x1F52u,{933u,787u,768u},3u},{0x1F54u,{933u,787u,769u},3u},{0x1F56u,{933u,787u,834u},3u},
    {0x1F80u,{7944u,921u,0u},2u},{0x1F81u,{7945u,921u,0u},2u},{0x1F82u,{7946u,921u,0u},2u},
    {0x1F83u,{7947u,921u,0u},2u},{0x1F84u,{7948u,921u,0u},2u},{0x1F85u,{7949u,921u,0u},2u},
    {0x1F86u,{7950u,921u,0u},2u},{0x1F87u,{7951u,921u,0u},2u},{0x1F88u,{7944u,921u,0u},2u},
    {0x1F89u,{7945u,921u,0u},2u},{0x1F8Au,{7946u,921u,0u},2u},{0x1F8Bu,{7947u,921u,0u},2u},
    {0x1F8Cu,{7948u,921u,0u},2u},{0x1F8Du,{7949u,921u,0u},2u},{0x1F8Eu,{7950u,921u,0u},2u},
    {0x1F8Fu,{7951u,921u,0u},2u},{0x1F90u,{7976u,921u,0u},2u},{0x1F91u,{7977u,921u,0u},2u},
    {0x1F92u,{7978u,921u,0u},2u},{0x1F93u,{7979u,921u,0u},2u},{0x1F94u,{7980u,921u,0u},2u},
    {0x1F95u,{7981u,921u,0u},2u},{0x1F96u,{7982u,921u,0u},2u},{0x1F97u,{7983u,921u,0u},2u},
    {0x1F98u,{7976u,921u,0u},2u},{0x1F99u,{7977u,921u,0u},2u},{0x1F9Au,{7978u,921u,0u},2u},
    {0x1F9Bu,{7979u,921u,0u},2u},{0x1F9Cu,{7980u,921u,0u},2u},{0x1F9Du,{7981u,921u,0u},2u},
    {0x1F9Eu,{7982u,921u,0u},2u},{0x1F9Fu,{7983u,921u,0u},2u},{0x1FA0u,{8040u,921u,0u},2u},
    {0x1FA1u,{8041u,921u,0u},2u},{0x1FA2u,{8042u,921u,0u},2u},{0x1FA3u,{8043u,921u,0u},2u},
    {0x1FA4u,{8044u,921u,0u},2u},{0x1FA5u,{8045u,921u,0u},2u},{0x1FA6u,{8046u,921u,0u},2u},
    {0x1FA7u,{8047u,921u,0u},2u},{0x1FA8u,{8040u,921u,0u},2u},{0x1FA9u,{8041u,921u,0u},2u},
    {0x1FAAu,{8042u,921u,0u},2u},{0x1FABu,{8043u,921u,0u},2u},{0x1FACu,{8044u,921u,0u},2u},
    {0x1FADu,{8045u,921u,0u},2u},{0x1FAEu,{8046u,921u,0u},2u},{0x1FAFu,{8047u,921u,0u},2u},
    {0x1FB2u,{8122u,921u,0u},2u},{0x1FB3u,{913u,921u,0u},2u},{0x1FB4u,{902u,921u,0u},2u},
    {0x1FB6u,{913u,834u,0u},2u},{0x1FB7u,{913u,834u,921u},3u},{0x1FBCu,{913u,921u,0u},2u},
    {0x1FC2u,{8138u,921u,0u},2u},{0x1FC3u,{919u,921u,0u},2u},{0x1FC4u,{905u,921u,0u},2u},
    {0x1FC6u,{919u,834u,0u},2u},{0x1FC7u,{919u,834u,921u},3u},{0x1FCCu,{919u,921u,0u},2u},
    {0x1FD2u,{921u,776u,768u},3u},{0x1FD3u,{921u,776u,769u},3u},{0x1FD6u,{921u,834u,0u},2u},
    {0x1FD7u,{921u,776u,834u},3u},{0x1FE2u,{933u,776u,768u},3u},{0x1FE3u,{933u,776u,769u},3u},
    {0x1FE4u,{929u,787u,0u},2u},{0x1FE6u,{933u,834u,0u},2u},{0x1FE7u,{933u,776u,834u},3u},
    {0x1FF2u,{8186u,921u,0u},2u},{0x1FF3u,{937u,921u,0u},2u},{0x1FF4u,{911u,921u,0u},2u},
    {0x1FF6u,{937u,834u,0u},2u},{0x1FF7u,{937u,834u,921u},3u},{0x1FFCu,{937u,921u,0u},2u},
    {0xFB00u,{70u,70u,0u},2u},{0xFB01u,{70u,73u,0u},2u},{0xFB02u,{70u,76u,0u},2u},
    {0xFB03u,{70u,70u,73u},3u},{0xFB04u,{70u,70u,76u},3u},{0xFB05u,{83u,84u,0u},2u},
    {0xFB06u,{83u,84u,0u},2u},{0xFB13u,{1348u,1350u,0u},2u},{0xFB14u,{1348u,1333u,0u},2u},
    {0xFB15u,{1348u,1339u,0u},2u},{0xFB16u,{1358u,1350u,0u},2u},{0xFB17u,{1348u,1341u,0u},2u},
};

static uint32_t s1_uc_lookup_run(const S1UcCaseRun *tbl, size_t n, uint32_t cp) {
    size_t lo = 0u, hi = n;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (cp < tbl[mid].lo) hi = mid;
        else if (cp > tbl[mid].hi) lo = mid + 1u;
        else {
            if (tbl[mid].step == 1u || ((cp - tbl[mid].lo) & 1u) == 0u) {
                return (uint32_t)((int32_t)cp + tbl[mid].delta);
            }
            return cp;
        }
    }
    return cp;
}

static const S1UcCaseMulti *s1_uc_lookup_upper_multi(uint32_t cp) {
    size_t lo = 0u, hi = sizeof(g_s1_uc_upper_multi) / sizeof(g_s1_uc_upper_multi[0]);
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        uint32_t k = g_s1_uc_upper_multi[mid].cp;
        if (cp < k) hi = mid;
        else if (cp > k) lo = mid + 1u;
        else return &g_s1_uc_upper_multi[mid];
    }
    return NULL;
}

static size_t s1_uc_utf8_decode_one(const uint8_t *p, size_t n, uint32_t *out_cp) {
    uint8_t b0 = p[0];
    if (b0 < 0x80u) { *out_cp = b0; return 1u; }
    if ((b0 & 0xE0u) == 0xC0u && n >= 2u && (p[1] & 0xC0u) == 0x80u) {
        uint32_t cp = ((uint32_t)(b0 & 0x1Fu) << 6) | (uint32_t)(p[1] & 0x3Fu);
        if (cp >= 0x80u) { *out_cp = cp; return 2u; }
    } else if ((b0 & 0xF0u) == 0xE0u && n >= 3u && (p[1] & 0xC0u) == 0x80u && (p[2] & 0xC0u) == 0x80u) {
        uint32_t cp = ((uint32_t)(b0 & 0x0Fu) << 12) | ((uint32_t)(p[1] & 0x3Fu) << 6)
                    | (uint32_t)(p[2] & 0x3Fu);
        if (cp >= 0x800u && (cp < 0xD800u || cp > 0xDFFFu)) { *out_cp = cp; return 3u; }
    } else if ((b0 & 0xF8u) == 0xF0u && n >= 4u && (p[1] & 0xC0u) == 0x80u
               && (p[2] & 0xC0u) == 0x80u && (p[3] & 0xC0u) == 0x80u) {
        uint32_t cp = ((uint32_t)(b0 & 0x07u) << 18) | ((uint32_t)(p[1] & 0x3Fu) << 12)
                    | ((uint32_t)(p[2] & 0x3Fu) << 6) | (uint32_t)(p[3] & 0x3Fu);
        if (cp >= 0x10000u && cp <= 0x10FFFFu) { *out_cp = cp; return 4u; }
    }
    *out_cp = 0xFFFFFFFFu;
    return 1u;
}

static size_t s1_uc_utf8_encode_cp(uint32_t cp, uint8_t *dst) {
    if (cp < 0x80u) { dst[0] = (uint8_t)cp; return 1u; }
    if (cp < 0x800u) {
        dst[0] = (uint8_t)(0xC0u | (cp >> 6));
        dst[1] = (uint8_t)(0x80u | (cp & 0x3Fu));
        return 2u;
    }
    if (cp < 0x10000u) {
        dst[0] = (uint8_t)(0xE0u | (cp >> 12));
        dst[1] = (uint8_t)(0x80u | ((cp >> 6) & 0x3Fu));
        dst[2] = (uint8_t)(0x80u | (cp & 0x3Fu));
        return 3u;
    }
    dst[0] = (uint8_t)(0xF0u | (cp >> 18));
    dst[1] = (uint8_t)(0x80u | ((cp >> 12) & 0x3Fu));
    dst[2] = (uint8_t)(0x80u | ((cp >> 6) & 0x3Fu));
    dst[3] = (uint8_t)(0x80u | (cp & 0x3Fu));
    return 4u;
}

static int s1_uc_is_cased(uint32_t cp) {
    if (cp < 0x80u) return (cp >= 'A' && cp <= 'Z') || (cp >= 'a' && cp <= 'z');
    if (cp == 0x0130u) return 1;
    if (s1_uc_lookup_run(g_s1_uc_lower_runs, sizeof(g_s1_uc_lower_runs) / sizeof(g_s1_uc_lower_runs[0]), cp) != cp) {
        return 1;
    }
    if (s1_uc_lookup_run(g_s1_uc_upper_runs, sizeof(g_s1_uc_upper_runs) / sizeof(g_s1_uc_upper_runs[0]), cp) != cp) {
        return 1;
    }
    return s1_uc_lookup_upper_multi(cp) != NULL;
}

static int s1_uc_is_case_ignorable(uint32_t cp) {
    if (cp == '\'' || cp == '.' || cp == ':' || cp == 0x00ADu || cp == 0x2019u || cp == 0x2018u) return 1;
    return cp >= 0x0300u && cp <= 0x036Fu;
}

static int s1_uc_is_final_sigma(const uint8_t *s, size_t n, size_t pos, size_t cw, int prev_cased) {
    if (!prev_cased) return 0;
    size_t i = pos + cw;
    while (i < n) {
        uint32_t cp = 0u;
        size_t w = s1_uc_utf8_decode_one(s + i, n - i, &cp);
        if (cp == 0xFFFFFFFFu) return 1;
        if (s1_uc_is_case_ignorable(cp)) { i += w; continue; }
        return s1_uc_is_cased(cp) ? 0 : 1;
    }
    return 1;
}

static size_t s1_uc_map_str(const uint8_t *src, size_t len, int to_upper, uint8_t *dst, int *out_all_ascii) {
    size_t out_len = 0u, i = 0u;
    int prev_cased = 0;
    while (i < len) {
        uint8_t b0 = src[i];
        if (b0 < 0x80u) {
            uint8_t d = b0;
            if (to_upper) {
                if (b0 >= 'a' && b0 <= 'z') d = (uint8_t)(b0 - 32u);
            } else {
                if (b0 >= 'A' && b0 <= 'Z') d = (uint8_t)(b0 + 32u);
                if ((b0 >= 'A' && b0 <= 'Z') || (b0 >= 'a' && b0 <= 'z')) prev_cased = 1;
                else if (!s1_uc_is_case_ignorable(b0)) prev_cased = 0;
            }
            if (dst) dst[out_len] = d;
            out_len += 1u;
            i += 1u;
            continue;
        }
        uint32_t cp = 0u;
        size_t cw = s1_uc_utf8_decode_one(src + i, len - i, &cp);
        if (cp == 0xFFFFFFFFu) {
            if (dst) dst[out_len] = b0;
            if (out_all_ascii) *out_all_ascii = 0;
            out_len += 1u;
            prev_cased = 0;
            i += 1u;
            continue;
        }
        if (to_upper) {
            const S1UcCaseMulti *mm = s1_uc_lookup_upper_multi(cp);
            if (mm != NULL) {
                for (uint8_t k = 0u; k < mm->len; ++k) {
                    uint8_t tmp[4];
                    uint32_t mc = (uint32_t)mm->out[k];
                    if (mc >= 0x80u && out_all_ascii) *out_all_ascii = 0;
                    size_t ew = s1_uc_utf8_encode_cp(mc, tmp);
                    if (dst) memcpy(dst + out_len, tmp, ew);
                    out_len += ew;
                }
            } else {
                uint32_t mapped = s1_uc_lookup_run(
                    g_s1_uc_upper_runs, sizeof(g_s1_uc_upper_runs) / sizeof(g_s1_uc_upper_runs[0]), cp);
                uint8_t tmp[4];
                if (mapped >= 0x80u && out_all_ascii) *out_all_ascii = 0;
                size_t ew = s1_uc_utf8_encode_cp(mapped, tmp);
                if (dst) memcpy(dst + out_len, tmp, ew);
                out_len += ew;
            }
        } else {
            if (cp == 0x0130u) {
                if (dst) { dst[out_len] = 0x69u; dst[out_len + 1u] = 0xCCu; dst[out_len + 2u] = 0x87u; }
                if (out_all_ascii) *out_all_ascii = 0;
                out_len += 3u;
                prev_cased = 1;
            } else if (cp == 0x03A3u && s1_uc_is_final_sigma(src, len, i, cw, prev_cased)) {
                if (dst) { dst[out_len] = 0xCFu; dst[out_len + 1u] = 0x82u; }
                if (out_all_ascii) *out_all_ascii = 0;
                out_len += 2u;
                prev_cased = 1;
            } else {
                uint32_t mapped = s1_uc_lookup_run(
                    g_s1_uc_lower_runs, sizeof(g_s1_uc_lower_runs) / sizeof(g_s1_uc_lower_runs[0]), cp);
                uint8_t tmp[4];
                if (mapped >= 0x80u && out_all_ascii) *out_all_ascii = 0;
                size_t ew = s1_uc_utf8_encode_cp(mapped, tmp);
                if (dst) memcpy(dst + out_len, tmp, ew);
                out_len += ew;
                if (mapped != cp || s1_uc_is_cased(cp)) prev_cased = 1;
                else if (!s1_uc_is_case_ignorable(cp)) prev_cased = 0;
            }
        }
        i += cw;
    }
    return out_len;
}

static S1_NOINLINE int64_t s1_str_case_slow(const S1Str *a, int to_upper) {
    int all_ascii = 1;
    size_t out_len = s1_uc_map_str(a->bytes, (size_t)a->len, to_upper, NULL, &all_ascii);
    if (out_len == 0u) return (int64_t)(uintptr_t)g_empty_str_ptr;
    S1Str *out = all_ascii ? s1_str_alloc_ascii((int64_t)out_len) : s1_str_alloc((int64_t)out_len);
    (void)s1_uc_map_str(a->bytes, (size_t)a->len, to_upper, out->bytes, NULL);
    return (int64_t)(uintptr_t)out;
}

int64_t s1_str_lower(int64_t s_ptr) {
    const S1Str *a = s1_as_str(s_ptr);
    if (a->len <= 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    if (__builtin_expect(s1_str_is_ascii(a), 1)) {
        S1Str *out = s1_str_alloc_ascii(a->len);
        for (int64_t i = 0; i < a->len; ++i) {
            uint8_t c = a->bytes[i];
            out->bytes[i] = (c >= 'A' && c <= 'Z') ? (uint8_t)(c + 32u) : c;
        }
        return (int64_t)(uintptr_t)out;
    }
    return s1_str_case_slow(a, 0);
}

int64_t s1_str_upper(int64_t s_ptr) {
    const S1Str *a = s1_as_str(s_ptr);
    if (a->len <= 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    if (__builtin_expect(s1_str_is_ascii(a), 1)) {
        S1Str *out = s1_str_alloc_ascii(a->len);
        for (int64_t i = 0; i < a->len; ++i) {
            uint8_t c = a->bytes[i];
            out->bytes[i] = (c >= 'a' && c <= 'z') ? (uint8_t)(c - 32u) : c;
        }
        return (int64_t)(uintptr_t)out;
    }
    return s1_str_case_slow(a, 1);
}

int64_t s1_bytes_from_words(int64_t buf_ptr, int64_t len) {
    if (len <= 0) return s1_bytes_empty();
    const int64_t *ws = (const int64_t *)(uintptr_t)buf_ptr;
    S1Str *out = s1_str_alloc(len);
    uint8_t orb = 0u;
    for (int64_t i = 0; i < len; ++i) {
        uint8_t b = (uint8_t)(ws[i] & 0xFF);
        out->bytes[i] = b;
        orb |= b;
    }
    if ((orb & 0x80u) == 0u) s1_hdr(out)->meta |= S1_STR_META_ASCII;
    return (int64_t)(uintptr_t)out;
}

int64_t s1_str_join(int64_t arr_ptr, int64_t sep_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const S1Str *sep = s1_as_str(sep_ptr);
    if (a->len <= 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    int64_t sep_len = sep->len > 0 ? sep->len : 0;
    int all_ascii = (a->len <= 1 || sep_len == 0) ? 1 : s1_str_is_ascii(sep);
    int64_t total = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        const S1Str *el = s1_as_str(s1_arr_at(a, i));
        if (el->len > 0) {
            total += el->len;
            if (all_ascii && !s1_str_is_ascii(el)) all_ascii = 0;
        }
        if (i + 1 < a->len) total += sep_len;
    }
    S1Str *out = all_ascii ? s1_str_alloc_ascii(total) : s1_str_alloc(total);
    int64_t pos = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        const S1Str *el = s1_as_str(s1_arr_at(a, i));
        if (el->len > 0) { memcpy(out->bytes + pos, el->bytes, (size_t)el->len); pos += el->len; }
        if (i + 1 < a->len && sep_len > 0) {
            memcpy(out->bytes + pos, sep->bytes, (size_t)sep_len); pos += sep_len;
        }
    }
    return (int64_t)(uintptr_t)out;
}

static uint8_t g_s1_stdin_buf[4096];
static size_t g_s1_stdin_pos = 0u;
static size_t g_s1_stdin_end = 0u;

static size_t s1_find_invalid_utf8_off(const uint8_t *p, size_t n) {
    size_t i = 0u;
    while (i < n) {
        uint8_t b0 = p[i];
        if (b0 < 0x80u) { i += 1u; continue; }
        if (b0 >= 0xC2u && b0 <= 0xDFu) {
            if (i + 1u < n && (p[i + 1u] & 0xC0u) == 0x80u) { i += 2u; continue; }
            return i;
        }
        if (b0 >= 0xE0u && b0 <= 0xEFu) {
            if (i + 2u < n) {
                uint8_t b1 = p[i + 1u], b2 = p[i + 2u];
                if ((b1 & 0xC0u) == 0x80u && (b2 & 0xC0u) == 0x80u
                    && !(b0 == 0xE0u && b1 < 0xA0u)
                    && !(b0 == 0xEDu && b1 >= 0xA0u)) {
                    i += 3u;
                    continue;
                }
            }
            return i;
        }
        if (b0 >= 0xF0u && b0 <= 0xF4u) {
            if (i + 3u < n) {
                uint8_t b1 = p[i + 1u], b2 = p[i + 2u], b3 = p[i + 3u];
                if ((b1 & 0xC0u) == 0x80u && (b2 & 0xC0u) == 0x80u && (b3 & 0xC0u) == 0x80u
                    && !(b0 == 0xF0u && b1 < 0x90u)
                    && !(b0 == 0xF4u && b1 >= 0x90u)) {
                    i += 4u;
                    continue;
                }
            }
            return i;
        }
        return i;
    }
    return n;
}

S1Word s1_stdin_lines_word(int64_t perm_tag, int64_t utf8_tag, int64_t io_tag) {
    size_t cap = 4096u, len = 0u;
    uint8_t *buf = (uint8_t *)malloc(cap);
    if (!buf) s1_oom_abort("s1_stdin_lines_word");
    if (g_s1_stdin_pos < g_s1_stdin_end) {
        size_t rem = g_s1_stdin_end - g_s1_stdin_pos;
        if (rem > cap) {
            uint8_t *nb = (uint8_t *)realloc(buf, rem);
            if (!nb) { free(buf); s1_oom_abort("s1_stdin_lines_word"); }
            buf = nb;
            cap = rem;
        }
        memcpy(buf, g_s1_stdin_buf + g_s1_stdin_pos, rem);
        len = rem;
        g_s1_stdin_pos = 0u;
        g_s1_stdin_end = 0u;
    }
    for (;;) {
        if (len + 4096u > cap) {
            if (cap > SIZE_MAX / 2u) { free(buf); s1_oom_abort("s1_stdin_lines_word"); }
            cap *= 2u;
            uint8_t *nb = (uint8_t *)realloc(buf, cap);
            if (!nb) { free(buf); s1_oom_abort("s1_stdin_lines_word"); }
            buf = nb;
        }
        int64_t n = s1_os_read_fd(0, buf + len, cap - len);
        if (n < 0) {
            int e = errno;
            if (e == EINTR) continue;
            g_s1_last_io_errno = e;
            free(buf);
            S1Word w = {(e == EACCES || e == EPERM) ? perm_tag : io_tag, 0};
            return w;
        }
        if (n == 0) break;
        len += (size_t)n;
    }
    if (len > (size_t)INT64_MAX) { free(buf); s1_oom_abort("s1_stdin_lines_word"); }
    int u8 = s1_valid_utf8(buf, (int64_t)len);
    if (u8 == 0) {
        g_s1_last_utf8_err_off = s1_find_invalid_utf8_off(buf, len);
        g_s1_last_io_errno = EILSEQ;
        free(buf);
        S1Word w = {utf8_tag, 0};
        return w;
    }
    int64_t acc = s1_arr_empty();
    size_t start = 0u;
    for (size_t i = 0u; i < len; ++i) {
        if (buf[i] == '\n') {
            size_t end = (i > start && buf[i - 1u] == '\r') ? (i - 1u) : i;
            S1Str *line = (u8 == 2) ? s1_str_alloc_ascii((int64_t)(end - start))
                                    : s1_str_alloc((int64_t)(end - start));
            if (end > start) {
                memcpy(line->bytes, buf + start, end - start);
                if (u8 != 2) s1_str_finalize_ascii(line);
            }
            acc = s1_arr_push_rc(acc, (int64_t)(uintptr_t)line, 1);
            start = i + 1u;
        }
    }
    if (start < len) {
        size_t end = (buf[len - 1u] == '\r') ? (len - 1u) : len;
        S1Str *line = (u8 == 2) ? s1_str_alloc_ascii((int64_t)(end - start))
                                : s1_str_alloc((int64_t)(end - start));
        if (end > start) {
            memcpy(line->bytes, buf + start, end - start);
            if (u8 != 2) s1_str_finalize_ascii(line);
        }
        acc = s1_arr_push_rc(acc, (int64_t)(uintptr_t)line, 1);
    }
    free(buf);
    g_s1_last_io_errno = 0;
    S1Word w = {0, acc};
    return w;
}

int64_t s1_stdin_lines(void) {
    if (g_s1_stdin_lines_cached) {
        if (g_s1_stdin_lines_cache != 0) s1_rc_dup(g_s1_stdin_lines_cache);
        return g_s1_stdin_lines_cache;
    }
    S1Word w = s1_stdin_lines_word(1, 2, 3);
    if (w.tag != 0) {
        if (w.tag == 2) {
            fprintf(stderr, "standard input: invalid UTF-8 at byte %zu\n", g_s1_last_utf8_err_off);
        } else {
            fprintf(stderr, "standard input: %s\n", strerror(g_s1_last_io_errno != 0 ? g_s1_last_io_errno : EIO));
        }
        fflush(stderr);
        exit(1);
    }
    if (!g_atexit_reg) { g_atexit_reg = 1; atexit(s1_rc_atexit); }
    g_s1_stdin_lines_cache = w.val;
    g_s1_stdin_lines_cached = 1;
    if (w.val != 0) s1_rc_dup(w.val);
    return w.val;
}

/* --- 6b. Exact Arbitrary-Precision Perceus-RC BigInt (Zero GC) --- */
#if defined(__SIZEOF_INT128__)
__extension__ typedef __int128 s1_i128;
__extension__ typedef unsigned __int128 s1_u128;
#endif

S1_INLINE int s1_val_has_bi_tag(int64_t v) {
    return (((uint64_t)v & S1_BI_TAG_MASK) == S1_BI_TAG_VAL);
}

S1_INLINE int s1_both_plain_i64(int64_t a, int64_t b) {
    return __builtin_expect(!s1_val_has_bi_tag(a) && !s1_val_has_bi_tag(b), 1);
}

S1_INLINE uint32_t s1_bi_slab_cls(uint32_t len) {
    if (len <= 4u) return 4u;  /* sizeof(S1BigInt) + 4*4 = 32 bytes = 4 words */
    if (len <= 12u) return 8u; /* sizeof(S1BigInt) + 12*4 = 64 bytes = 8 words */
    return 0u;
}

static S1_NOINLINE void s1_bi_free_push_slow(uint32_t sl) {
    size_t ncap = g_bi_free_cap == 0u ? 16u : g_bi_free_cap * 2u;
    if (ncap <= g_bi_free_cap || ncap > SIZE_MAX / sizeof(uint32_t)) {
        s1_oom_abort("s1_bi_free_push_slow");
    }
    uint32_t *nf = (uint32_t *)realloc(g_bi_free, ncap * sizeof(uint32_t));
    if (nf == NULL) s1_oom_abort("s1_bi_free_push_slow");
    g_bi_free = nf;
    g_bi_free_cap = ncap;
    g_bi_free[g_bi_free_len++] = sl;
}

static inline S1BigInt *s1_bi_lookup(int64_t v) {
    uint64_t u = (uint64_t)v;
    if (__builtin_expect((u & S1_BI_TAG_MASK) != S1_BI_TAG_VAL, 1)) return NULL;
    uint32_t sl = (uint32_t)(u & S1_BI_SLOT_MAX);
    if (__builtin_expect(sl == 0u, 0)) return NULL;
    if (__builtin_expect(g_s1_bigint_active == 0, 1)) {
        if (__builtin_expect(s1_rt_strict_on(), 0)) {
            if ((sl == 1u && g_bi_slot1_used != 0u) || (sl >= 2u && sl < g_bi_next_slot)) {
                s1_strict_trap("s1_bi_lookup", "dangling BigInt handle (use-after-free)", (uintptr_t)v, (uint64_t)sl);
            }
        }
        return NULL;
    }
    if (__builtin_expect(sl == 1u, 1)) {
        S1BigInt *bi1 = g_bi_slot1;
        if (bi1 != NULL) {
            return (bi1->slot == 1u && bi1->magic == S1_BI_MAGIC) ? bi1 : NULL;
        }
        if (__builtin_expect(s1_rt_strict_on(), 0) && g_bi_slot1_used != 0u) {
            s1_strict_trap("s1_bi_lookup", "dangling BigInt handle (use-after-free)", (uintptr_t)v, 1u);
        }
        return NULL;
    }
    if ((size_t)sl >= g_bi_slots_cap) return NULL;
    S1BigInt *bi = g_bi_slots[sl];
    if (bi != NULL) {
        return (bi->slot == sl && bi->magic == S1_BI_MAGIC) ? bi : NULL;
    }
    if (__builtin_expect(s1_rt_strict_on(), 0) && sl < g_bi_next_slot) {
        s1_strict_trap("s1_bi_lookup", "dangling BigInt handle (use-after-free)", (uintptr_t)v, (uint64_t)sl);
    }
    return NULL;
}

static inline int s1_is_bi(int64_t w) { return s1_bi_lookup(w) != NULL; }

static inline int s1_bi_fits_i64(const S1BigInt *bi, int64_t *out) {
    if (bi->len == 0u) { *out = 0; return 1; }
    if (bi->len > 2u) return 0;
    uint64_t mag = (uint64_t)bi->limbs[0] | (bi->len == 2u ? ((uint64_t)bi->limbs[1] << 32) : 0ULL);
    if (bi->sign > 0 && mag <= (uint64_t)INT64_MAX) { *out = (int64_t)mag; return 1; }
    if (bi->sign < 0 && mag <= ((uint64_t)INT64_MAX + 1ULL)) { *out = (int64_t)(0ULL - mag); return 1; }
    return 0;
}

static S1_NOINLINE int64_t s1_idx_clamp_i64_slow(int64_t v) {
    S1BigInt *bi = s1_bi_lookup(v);
    if (bi == NULL) return v;
    int64_t iv = 0;
    if (s1_bi_fits_i64(bi, &iv)) return iv;
    return bi->sign < 0 ? INT64_MIN : INT64_MAX;
}

static S1_NOINLINE void s1_int_dup_slow(int64_t v) {
    if (__builtin_expect(g_s1_rt_strict_nz == 0u, 1)) {
        if (__builtin_expect(!s1_val_has_bi_tag(v), 1)) return;
        uint32_t sl = (uint32_t)((uint64_t)v & S1_BI_SLOT_MAX);
        if (__builtin_expect(sl == 0u, 0)) return;
        S1BigInt *bi = (sl == 1u)
            ? g_bi_slot1
            : ((sl >= 2u && (size_t)sl < g_bi_slots_cap) ? g_bi_slots[sl] : NULL);
        if (bi != NULL && bi->slot == sl && bi->magic == S1_BI_MAGIC) {
            S1RcHdr *h = s1_hdr(bi);
            if (__builtin_expect(h->rc != S1_RC_IMMORTAL, 1)) h->rc += 1u;
        }
        return;
    }
    S1BigInt *bi = s1_bi_lookup(v);
    if (bi != NULL) s1_rc_dup((int64_t)(uintptr_t)bi);
}

void s1_int_dup(int64_t v) {
#if S1_X86_64_GNU_ASM
    __asm__ goto("testb $3, %0\n\tjne %l[dup_act]" : : "m"(g_s1_slow_flags) : "cc" : dup_act);
    return;
dup_act:;
#else
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) return;
#endif
    if (__builtin_expect(g_s1_slow_flags == 2u, 1)) {
        if (__builtin_expect(v == g_bi_slot1_handle, 0)) {
            S1BigInt *bi = g_bi_slot1;
            if (__builtin_expect(bi != NULL, 1)) {
                S1RcHdr *h = s1_hdr(bi);
                if (__builtin_expect(h->rc != S1_RC_IMMORTAL, 1)) h->rc += 1u;
            }
            return;
        }
        if (__builtin_expect(!s1_val_has_bi_tag(v), 1)) return;
    }
    s1_int_dup_slow(v);
}

static S1_NOINLINE void s1_int_drop_slow(int64_t v) {
    if (__builtin_expect(g_s1_rt_strict_nz == 0u, 1)) {
        if (__builtin_expect(!s1_val_has_bi_tag(v), 1)) return;
        uint32_t sl = (uint32_t)((uint64_t)v & S1_BI_SLOT_MAX);
        if (__builtin_expect(sl == 0u, 0)) return;
        S1BigInt *bi = (sl == 1u)
            ? g_bi_slot1
            : ((sl >= 2u && (size_t)sl < g_bi_slots_cap) ? g_bi_slots[sl] : NULL);
        if (__builtin_expect(bi == NULL || bi->slot != sl || bi->magic != S1_BI_MAGIC, 0)) {
            return;
        }
        S1RcHdr *h = s1_hdr(bi);
        if (__builtin_expect(h->rc == 1u, 1)) {
            bi->magic = 0u;
            if (sl == 1u) {
                g_bi_slot1 = NULL;
                g_bi_slot1_handle = (int64_t)S1_BI_TAG_VAL;
            } else {
                g_bi_slots[sl] = NULL;
                if (__builtin_expect(g_bi_free_len < g_bi_free_cap, 1)) {
                    g_bi_free[g_bi_free_len++] = sl;
                } else {
                    s1_bi_free_push_slow(sl);
                }
            }
            int64_t rem_act = g_s1_bigint_active - 1;
            g_s1_bigint_active = rem_act;
            if (__builtin_expect(rem_act == 0, 1)) {
                uint8_t sf = (uint8_t)(g_s1_slow_flags & (uint8_t)~2u);
                g_s1_slow_flags = sf;
                g_s1_fast_ptr_floor = (sf == 0u) ? 0 : INT64_MAX;
            }
            bi->slot = 0u;
            uint32_t cls = (uint32_t)(h->meta >> 16);
            if (__builtin_expect(cls == 4u && g_s1_node_hot[4u] == NULL, 1)) {
                h->meta = (4ULL << 3) + S1_KIND_BOX;
                g_s1_node_hot[4u] = (void *)bi;
                return;
            }
            s1_rc_free_node_cls_nostrict(bi, h, cls);
            return;
        }
        if (__builtin_expect(h->rc != S1_RC_IMMORTAL, 1)) h->rc -= 1u;
        return;
    }
    S1BigInt *bi = s1_bi_lookup(v);
    if (bi != NULL) s1_rc_drop((int64_t)(uintptr_t)bi);
}

void s1_int_drop(int64_t v) {
#if S1_X86_64_GNU_ASM
    __asm__ goto("testb $3, %0\n\tjne %l[drop_act]" : : "m"(g_s1_slow_flags) : "cc" : drop_act);
    return;
drop_act:;
#else
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) return;
#endif
    if (__builtin_expect(g_s1_slow_flags == 2u, 1)) {
        if (__builtin_expect(v == g_bi_slot1_handle, 1)) {
            if (__builtin_expect(g_bi_inline1.hdr.rc == 1u, 1)) {
                g_bi_inline1.hdr.rc = 0u;
                g_bi_inline1.magic = 0u;
                g_bi_slot1 = NULL;
                g_bi_slot1_handle = (int64_t)S1_BI_TAG_VAL;
                int64_t rem_act = g_s1_bigint_active - 1;
                g_s1_bigint_active = rem_act;
                if (__builtin_expect(rem_act == 0, 1)) {
                    g_s1_slow_flags = 0u;
                    g_s1_fast_ptr_floor = 0;
                }
                return;
            }
            s1_int_drop_slow(v);
            return;
        }
        if (__builtin_expect(!s1_val_has_bi_tag(v), 1)) return;
    }
    s1_int_drop_slow(v);
}

/* Polymorphic #any RC dup/drop for generic type-variable values (C106). */
void s1_any_rc_dup(int64_t w) {
    if (s1_is_bi(w)) { s1_int_dup(w); return; }
    if (s1_is_live_heap_obj(w)) { s1_rc_dup(w); }
}

void s1_any_rc_drop(int64_t w) {
    if (s1_is_bi(w)) { s1_int_drop(w); return; }
    if (s1_is_live_heap_obj(w)) { s1_rc_drop(w); }
}


static S1_NOINLINE void s1_bi_too_many_abort(void) {
    fprintf(stderr, "zed-s1-rt: too many big integers\n");
    fflush(stdout);
    fflush(stderr);
    abort();
}

static S1_NOINLINE uint32_t s1_bi_alloc_slot_slow(void) {
    uint32_t sl = 0u;
    if (g_bi_free_len > 0u) {
        sl = g_bi_free[--g_bi_free_len];
    } else {
        if (g_bi_next_slot > S1_BI_SLOT_MAX) s1_bi_too_many_abort();
        sl = g_bi_next_slot++;
    }
    if ((size_t)sl >= g_bi_slots_cap) {
        size_t max_cap = (size_t)S1_BI_SLOT_MAX + 1u;
        size_t ncap = g_bi_slots_cap == 0u ? 32u : g_bi_slots_cap * 2u;
        while (ncap <= (size_t)sl) {
            if (ncap > max_cap / 2u) { ncap = max_cap; break; }
            ncap *= 2u;
        }
        if (ncap > max_cap) ncap = max_cap;
        if (ncap > SIZE_MAX / sizeof(S1BigInt *)) s1_oom_abort("s1_bi_alloc_slot_slow");
        S1BigInt **ns = (S1BigInt **)realloc(g_bi_slots, ncap * sizeof(S1BigInt *));
        if (ns == NULL) s1_oom_abort("s1_bi_alloc_slot_slow");
        memset(ns + g_bi_slots_cap, 0, (ncap - g_bi_slots_cap) * sizeof(S1BigInt *));
        g_bi_slots = ns;
        g_bi_slots_cap = ncap;
    }
    return sl;
}

S1_INLINE uint32_t s1_bi_alloc_slot(void) {
    if (__builtin_expect(g_bi_slot1 == NULL, 1)) {
        g_bi_slot1_used = 1u;
        return 1u;
    }
    if (__builtin_expect(g_bi_free_len > 0u, 1)) {
        uint32_t sl = g_bi_free[g_bi_free_len - 1u];
        if (__builtin_expect((size_t)sl < g_bi_slots_cap, 1)) {
            g_bi_free_len -= 1u;
            return sl;
        }
    }
    return s1_bi_alloc_slot_slow();
}

S1_INLINE void s1_bi_store_slot(uint32_t sl, S1BigInt *bi, int64_t handle) {
    if (__builtin_expect(sl == 1u, 1)) {
        g_bi_slot1 = bi;
        g_bi_slot1_handle = handle;
        uint64_t lo = (uint64_t)bi->limbs[0] | (bi->len >= 2u ? ((uint64_t)bi->limbs[1] << 32) : 0ULL);
        g_bi_slot1_lo = (bi->sign < 0) ? (0ULL - lo) : lo;
    } else {
        g_bi_slots[sl] = bi;
    }
}

#if defined(__SIZEOF_INT128__)
static S1_NOINLINE int64_t s1_bi_from_i128_slow(s1_i128 v) {
    int32_t sign = (v < 0) ? -1 : 1;
    s1_u128 mag = (v < 0) ? ((s1_u128)0 - (s1_u128)v) : (s1_u128)v;
    uint64_t lo = (uint64_t)mag;
    uint64_t hi = (uint64_t)(mag >> 64);
    uint32_t len = (hi == 0ULL) ? 2u : (((hi >> 32) == 0ULL) ? 3u : 4u);
    uint32_t sl = s1_bi_alloc_slot();
    S1BigInt *bi = (S1BigInt *)s1_slab_alloc_cls(
        4u, s1_meta_pack(S1_KIND_STR, S1_AUX_BIGINT, 4u));
    bi->sign = sign;
    bi->slot = sl;
    bi->len = len;
    bi->magic = S1_BI_MAGIC;
#if S1_LITTLE_ENDIAN
    memcpy(bi->limbs, &lo, 8u);
    memcpy(bi->limbs + 2, &hi, 8u);
#else
    bi->limbs[0] = (uint32_t)lo;
    bi->limbs[1] = (uint32_t)(lo >> 32);
    if (len >= 3u) bi->limbs[2] = (uint32_t)hi;
    if (len == 4u) bi->limbs[3] = (uint32_t)(hi >> 32);
#endif
    int64_t handle = s1_bi_pack_handle(sl);
    s1_bi_store_slot(sl, bi, handle);
    g_s1_bigint_active += 1;
    g_s1_slow_flags |= 2u;
    g_s1_fast_ptr_floor = INT64_MAX;
    return handle;
}

/* Frameless zero-alloc fast path for overflowing 128-bit i64 ops (non-strict, slot 1 free). */
static S1_NOINLINE int64_t s1_bi_from_i128_overflow(s1_i128 v) {
    if (__builtin_expect(g_s1_rt_strict_nz == 0u && g_bi_slot1 == NULL, 1)) {
        g_bi_slot1_used = 1u;
        int64_t handle = s1_bi_pack_handle(1u);
        g_bi_slot1_lo = (uint64_t)v;
        int32_t sign = (v < 0) ? -1 : 1;
        s1_u128 mag = (v < 0) ? ((s1_u128)0 - (s1_u128)v) : (s1_u128)v;
        uint64_t lo = (uint64_t)mag;
        uint64_t hi = (uint64_t)(mag >> 64);
        uint32_t len = 2u + (uint32_t)(hi != 0ULL) + (uint32_t)((hi >> 32) != 0ULL);
        g_bi_inline1.hdr.rc = 1u;
        g_bi_inline1.sign = sign;
        g_bi_inline1.slot = 1u;
        g_bi_inline1.len = len;
        g_bi_inline1.magic = S1_BI_MAGIC;
#if S1_LITTLE_ENDIAN
        memcpy(g_bi_inline1.limbs, &lo, 8u);
        memcpy(g_bi_inline1.limbs + 2, &hi, 8u);
#else
        g_bi_inline1.limbs[0] = (uint32_t)lo;
        g_bi_inline1.limbs[1] = (uint32_t)(lo >> 32);
        if (len >= 3u) g_bi_inline1.limbs[2] = (uint32_t)hi;
        if (len == 4u) g_bi_inline1.limbs[3] = (uint32_t)(hi >> 32);
#endif
        g_bi_slot1 = (S1BigInt *)(void *)&g_bi_inline1.sign;
        g_bi_slot1_handle = handle;
        g_s1_bigint_active += 1;
        g_s1_slow_flags |= 2u;
        g_s1_fast_ptr_floor = INT64_MAX;
        return handle;
    }
    return s1_bi_from_i128_slow(v);
}

/* Specialized zero-branch overflow path when caller ALREADY proved `(g_s1_slow_flags & 3u) == 0u`
 * (hence `g_s1_rt_strict_nz == 0u`, `g_s1_bigint_active == 0`, and `g_bi_slot1 == NULL`).
 * `noipa` preserves tail-call `jmp` from `s1_int_mul_slow` / `s1_int_add_slow` / `s1_int_sub_slow`. */
#if defined(__GNUC__) && !defined(__clang__) && __GNUC__ >= 8
#define S1_NOIPA __attribute__((noinline, noclone, noipa))
#else
#define S1_NOIPA S1_NOINLINE
#endif
static S1_NOIPA int64_t s1_bi_from_i128_from_zero(s1_i128 v) {
    g_bi_slot1_used = 1u;
    int64_t handle = s1_bi_pack_handle(1u);
    g_bi_slot1_lo = (uint64_t)v;
    int32_t sign = 1;
    s1_u128 mag = (s1_u128)v;
    if (__builtin_expect(v < 0, 0)) {
        sign = -1;
        mag = (s1_u128)0 - mag;
    }
    uint64_t lo = (uint64_t)mag;
    uint64_t hi = (uint64_t)(mag >> 64);
    uint32_t len = 2u + (uint32_t)(hi != 0ULL) + (uint32_t)((hi >> 32) != 0ULL);
    g_bi_inline1.hdr.rc = 1u;
    g_bi_inline1.sign = sign;
    g_bi_inline1.slot = 1u;
    g_bi_inline1.len = len;
    g_bi_inline1.magic = S1_BI_MAGIC;
#if S1_LITTLE_ENDIAN
    memcpy(g_bi_inline1.limbs, &lo, 8u);
    memcpy(g_bi_inline1.limbs + 2, &hi, 8u);
#else
    g_bi_inline1.limbs[0] = (uint32_t)lo;
    g_bi_inline1.limbs[1] = (uint32_t)(lo >> 32);
    if (len >= 3u) g_bi_inline1.limbs[2] = (uint32_t)hi;
    if (len == 4u) g_bi_inline1.limbs[3] = (uint32_t)(hi >> 32);
#endif
    g_bi_slot1 = (S1BigInt *)(void *)&g_bi_inline1.sign;
    g_bi_slot1_handle = handle;
    g_s1_bigint_active = 1;
    g_s1_slow_flags |= 2u;
    g_s1_fast_ptr_floor = INT64_MAX;
    return handle;
}

/* Reconstructs exact signed 128-bit add/sub overflow directly from wrapped 64-bit result `r`
 * (precondition: `(g_s1_slow_flags & 3u) == 0u`). */
static S1_NOIPA int64_t s1_bi_from_addsub_ovf_r(int64_t r) {
    s1_u128 hi = (r < 0) ? (s1_u128)0 : (s1_u128)UINT64_MAX;
    return s1_bi_from_i128_from_zero((s1_i128)((hi << 64) | (uint64_t)r));
}
#endif

static int64_t s1_bi_alloc_mag(int32_t sign, const uint32_t *limbs, uint32_t len) {
    while (len > 0u && limbs[len - 1u] == 0u) len -= 1u;
    if (len == 0u) return 0;
    uint32_t sl = s1_bi_alloc_slot();
    uint32_t cls = s1_bi_slab_cls(len);
    S1BigInt *bi = (S1BigInt *)(cls != 0u
        ? s1_slab_alloc_cls(cls, s1_meta_pack(S1_KIND_STR, S1_AUX_BIGINT, (uint64_t)cls))
        : s1_rc_alloc_raw_slow(
            sizeof(S1BigInt) + (size_t)len * sizeof(uint32_t),
            s1_meta_pack(S1_KIND_STR, S1_AUX_BIGINT, 0u)));
    bi->sign = sign;
    bi->slot = sl;
    bi->len = len;
    bi->magic = S1_BI_MAGIC;
    memcpy(bi->limbs, limbs, (size_t)len * sizeof(uint32_t));
    int64_t handle = s1_bi_pack_handle(sl);
    s1_bi_store_slot(sl, bi, handle);
    g_s1_bigint_active += 1;
    g_s1_slow_flags |= 2u;
    s1_sync_fast_floors();
    return handle;
}

static S1_NOINLINE int64_t s1_bi_box_i64(int64_t v) {
    uint32_t limbs[2];
    int32_t sign = (v < 0) ? -1 : 1;
    uint64_t mag = (v < 0) ? (0ULL - (uint64_t)v) : (uint64_t)v;
    limbs[0] = (uint32_t)(mag & 0xFFFFFFFFULL);
    limbs[1] = (uint32_t)(mag >> 32);
    uint32_t len = limbs[1] != 0u ? 2u : 1u;
    return s1_bi_alloc_mag(sign, limbs, len);
}

S1_INLINE int64_t s1_bi_sanitize_i64(int64_t v) {
    if (__builtin_expect(s1_val_has_bi_tag(v), 0)) return s1_bi_box_i64(v);
    return v;
}

int64_t s1_bi_box_if_reserved(int64_t v) {
    return s1_bi_sanitize_i64(v);
}

static int64_t s1_bi_from_mag(int32_t sign, const uint32_t *limbs, uint32_t len) {
    while (len > 0u && limbs[len - 1u] == 0u) len -= 1u;
    if (len == 0u) return 0;
    if (len <= 2u) {
        uint64_t mag = (uint64_t)limbs[0] | (len == 2u ? ((uint64_t)limbs[1] << 32) : 0ULL);
        if (sign > 0 && mag <= (uint64_t)INT64_MAX) {
            int64_t iv = (int64_t)mag;
            if (__builtin_expect(!s1_val_has_bi_tag(iv), 1)) return iv;
        }
        if (sign < 0 && mag <= ((uint64_t)INT64_MAX + 1ULL)) {
            int64_t iv = (int64_t)(0ULL - mag);
            if (__builtin_expect(!s1_val_has_bi_tag(iv), 1)) return iv;
        }
    }
    return s1_bi_alloc_mag(sign, limbs, len);
}

typedef struct S1BiView {
    int32_t sign;
    uint32_t len;
    const uint32_t *limbs;
    uint32_t tmp[2];
} S1BiView;

static void s1_bi_view(int64_t v, S1BiView *out) {
    S1BigInt *bi = s1_bi_lookup(v);
    if (bi != NULL) {
        out->sign = bi->sign;
        out->len = bi->len;
        out->limbs = bi->limbs;
        return;
    }
    if (v == 0) {
        out->sign = 0;
        out->len = 0u;
        out->limbs = out->tmp;
        return;
    }
    uint64_t mag = v < 0 ? (0ULL - (uint64_t)v) : (uint64_t)v;
    out->sign = v < 0 ? -1 : 1;
    out->tmp[0] = (uint32_t)(mag & 0xFFFFFFFFULL);
    out->tmp[1] = (uint32_t)(mag >> 32);
    out->len = out->tmp[1] != 0u ? 2u : 1u;
    out->limbs = out->tmp;
}

static int s1_bi_ucmp(const uint32_t *a, uint32_t alen, const uint32_t *b, uint32_t blen) {
    while (alen > 0u && a[alen - 1u] == 0u) alen -= 1u;
    while (blen > 0u && b[blen - 1u] == 0u) blen -= 1u;
    if (alen != blen) return alen < blen ? -1 : 1;
    for (uint32_t i = alen; i > 0u; --i) {
        uint32_t av = a[i - 1u], bv = b[i - 1u];
        if (av != bv) return av < bv ? -1 : 1;
    }
    return 0;
}

static uint32_t s1_bi_uadd(const uint32_t *a, uint32_t alen, const uint32_t *b, uint32_t blen, uint32_t *out) {
    uint32_t n = alen > blen ? alen : blen;
    uint64_t carry = 0ULL;
    for (uint32_t i = 0u; i < n; ++i) {
        uint64_t sum = carry + (i < alen ? (uint64_t)a[i] : 0ULL) + (i < blen ? (uint64_t)b[i] : 0ULL);
        out[i] = (uint32_t)(sum & 0xFFFFFFFFULL);
        carry = sum >> 32;
    }
    if (carry != 0ULL) out[n++] = (uint32_t)carry;
    return n;
}

static uint32_t s1_bi_usub(const uint32_t *a, uint32_t alen, const uint32_t *b, uint32_t blen, uint32_t *out) {
    uint64_t borrow = 0ULL;
    for (uint32_t i = 0u; i < alen; ++i) {
        uint64_t av = (uint64_t)a[i];
        uint64_t bv = (i < blen ? (uint64_t)b[i] : 0ULL) + borrow;
        if (av >= bv) {
            out[i] = (uint32_t)(av - bv);
            borrow = 0ULL;
        } else {
            out[i] = (uint32_t)(((1ULL << 32) + av) - bv);
            borrow = 1ULL;
        }
    }
    uint32_t n = alen;
    while (n > 0u && out[n - 1u] == 0u) n -= 1u;
    return n;
}

static int64_t s1_bi_add_views(const S1BiView *a, const S1BiView *b, int32_t b_sign_mul) {
    int32_t sa = a->sign;
    int32_t sb = b->sign * b_sign_mul;
    if (sa == 0) return s1_bi_from_mag(sb, b->limbs, b->len);
    if (sb == 0) return s1_bi_from_mag(sa, a->limbs, a->len);
    uint32_t cap = (a->len > b->len ? a->len : b->len) + 1u;
    uint32_t stk[16] = {0};
    uint32_t *buf = cap <= 16u ? stk : (uint32_t *)malloc((size_t)cap * sizeof(uint32_t));
    if (buf == NULL) s1_oom_abort("s1_bi_add_views");
    int64_t res;
    if (sa == sb) {
        uint32_t n = s1_bi_uadd(a->limbs, a->len, b->limbs, b->len, buf);
        res = s1_bi_from_mag(sa, buf, n);
    } else {
        int c = s1_bi_ucmp(a->limbs, a->len, b->limbs, b->len);
        if (c == 0) {
            res = 0;
        } else if (c > 0) {
            uint32_t n = s1_bi_usub(a->limbs, a->len, b->limbs, b->len, buf);
            res = s1_bi_from_mag(sa, buf, n);
        } else {
            uint32_t n = s1_bi_usub(b->limbs, b->len, a->limbs, a->len, buf);
            res = s1_bi_from_mag(sb, buf, n);
        }
    }
    if (buf != stk) free(buf);
    return res;
}

static S1_NOINLINE int64_t s1_int_add_bi_slow(int64_t a, int64_t b) {
    if (s1_both_plain_i64(a, b)) {
        int64_t r;
        if (__builtin_expect(!__builtin_add_overflow(a, b, &r), 1)) return s1_bi_sanitize_i64(r);
#if defined(__SIZEOF_INT128__)
        return s1_bi_from_i128_overflow((s1_i128)a + (s1_i128)b);
#endif
    }
    S1BiView va, vb;
    s1_bi_view(a, &va);
    s1_bi_view(b, &vb);
    return s1_bi_add_views(&va, &vb, 1);
}

int64_t s1_int_add_slow(int64_t a, int64_t b) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) {
        int64_t r;
        if (__builtin_expect(!__builtin_add_overflow(a, b, &r), 1)) return s1_bi_sanitize_i64(r);
#if defined(__SIZEOF_INT128__)
        return s1_bi_from_addsub_ovf_r(r);
#endif
    }
    return s1_int_add_bi_slow(a, b);
}

static S1_NOINLINE int64_t s1_int_sub_bi_slow(int64_t a, int64_t b) {
    if (s1_both_plain_i64(a, b)) {
        int64_t r;
        if (__builtin_expect(!__builtin_sub_overflow(a, b, &r), 1)) return s1_bi_sanitize_i64(r);
#if defined(__SIZEOF_INT128__)
        return s1_bi_from_i128_overflow((s1_i128)a - (s1_i128)b);
#endif
    }
    S1BiView va, vb;
    s1_bi_view(a, &va);
    s1_bi_view(b, &vb);
    return s1_bi_add_views(&va, &vb, -1);
}

int64_t s1_int_sub_slow(int64_t a, int64_t b) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) {
        int64_t r;
        if (__builtin_expect(!__builtin_sub_overflow(a, b, &r), 1)) return s1_bi_sanitize_i64(r);
#if defined(__SIZEOF_INT128__)
        return s1_bi_from_addsub_ovf_r(r);
#endif
    }
    return s1_int_sub_bi_slow(a, b);
}

static S1_NOINLINE int64_t s1_int_neg_bi_slow(int64_t a) {
    if (__builtin_expect(!s1_val_has_bi_tag(a), 1)) {
        if (__builtin_expect(a != INT64_MIN, 1)) return s1_bi_sanitize_i64(-a);
#if defined(__SIZEOF_INT128__)
        return s1_bi_from_i128_overflow(-(s1_i128)a);
#endif
    }
    S1BiView va;
    s1_bi_view(a, &va);
    if (va.sign == 0) return 0;
    return s1_bi_from_mag(-va.sign, va.limbs, va.len);
}

int64_t s1_int_neg_slow(int64_t a) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) {
        if (__builtin_expect(a != INT64_MIN, 1)) return s1_bi_sanitize_i64(-a);
#if defined(__SIZEOF_INT128__)
        return s1_bi_from_i128_from_zero(-(s1_i128)a);
#endif
    }
    return s1_int_neg_bi_slow(a);
}

static S1_NOINLINE int64_t s1_int_mul_bi_slow(int64_t a, int64_t b) {
    if (s1_both_plain_i64(a, b)) {
        int64_t r;
        if (__builtin_expect(!__builtin_mul_overflow(a, b, &r), 1)) return s1_bi_sanitize_i64(r);
#if defined(__SIZEOF_INT128__)
        return s1_bi_from_i128_overflow((s1_i128)a * (s1_i128)b);
#endif
    }
    S1BiView va, vb;
    s1_bi_view(a, &va);
    s1_bi_view(b, &vb);
    if (va.sign == 0 || vb.sign == 0) return 0;
    uint32_t cap = va.len + vb.len;
    uint32_t stk[32];
    uint32_t *buf = cap <= 32u ? stk : (uint32_t *)malloc((size_t)cap * sizeof(uint32_t));
    if (buf == NULL) s1_oom_abort("s1_int_mul_bi_slow");
    memset(buf, 0, (size_t)cap * sizeof(uint32_t));
    for (uint32_t i = 0u; i < va.len; ++i) {
        uint64_t carry = 0ULL;
        uint64_t ai = (uint64_t)va.limbs[i];
        for (uint32_t j = 0u; j < vb.len; ++j) {
            uint64_t cur = (uint64_t)buf[i + j] + ai * (uint64_t)vb.limbs[j] + carry;
            buf[i + j] = (uint32_t)(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
        }
        buf[i + vb.len] = (uint32_t)carry;
    }
    int64_t res = s1_bi_from_mag(va.sign * vb.sign, buf, cap);
    if (buf != stk) free(buf);
    return res;
}

int64_t s1_int_mul_slow(int64_t a, int64_t b) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) {
        int64_t r;
        if (__builtin_expect(!__builtin_mul_overflow(a, b, &r), 1)) return s1_bi_sanitize_i64(r);
#if defined(__SIZEOF_INT128__)
        return s1_bi_from_i128_from_zero((s1_i128)a * (s1_i128)b);
#endif
    }
    return s1_int_mul_bi_slow(a, b);
}

static void s1_bi_udivmod(
    const uint32_t *u, uint32_t m,
    const uint32_t *v, uint32_t n,
    uint32_t *q, uint32_t *qlen_out,
    uint32_t *r, uint32_t *rlen_out
) {
    if (n == 1u) {
        uint64_t rem = 0ULL;
        uint64_t d = (uint64_t)v[0];
        for (uint32_t i = m; i > 0u; --i) {
            uint64_t cur = (rem << 32) | (uint64_t)u[i - 1u];
            q[i - 1u] = (uint32_t)(cur / d);
            rem = cur % d;
        }
        uint32_t ql = m;
        while (ql > 0u && q[ql - 1u] == 0u) ql -= 1u;
        *qlen_out = ql;
        if (rem != 0ULL) { r[0] = (uint32_t)rem; *rlen_out = 1u; } else { *rlen_out = 0u; }
        return;
    }
    memset(q, 0, (size_t)m * sizeof(uint32_t));
    uint32_t rl = 0u;
    uint32_t top = u[m - 1u];
    uint32_t top_bits = 0u;
    while (top != 0u) { top >>= 1u; top_bits += 1u; }
    uint32_t total_bits = (m - 1u) * 32u + top_bits;
    for (uint32_t bit = total_bits; bit > 0u; --bit) {
        uint32_t bi = bit - 1u;
        uint32_t carry = (u[bi >> 5] >> (bi & 31u)) & 1u;
        for (uint32_t j = 0u; j < rl; ++j) {
            uint32_t next_c = r[j] >> 31u;
            r[j] = (r[j] << 1u) | carry;
            carry = next_c;
        }
        if (carry != 0u) r[rl++] = carry;
        if (rl >= n && s1_bi_ucmp(r, rl, v, n) >= 0) {
            rl = s1_bi_usub(r, rl, v, n, r);
            q[bi >> 5] |= (1u << (bi & 31u));
        }
    }
    uint32_t ql = m;
    while (ql > 0u && q[ql - 1u] == 0u) ql -= 1u;
    *qlen_out = ql;
    *rlen_out = rl;
}

static int64_t s1_bi_divmod_slow(int64_t a, int64_t b, int want_rem) {
    S1BiView va, vb;
    s1_bi_view(a, &va);
    s1_bi_view(b, &vb);
    if (vb.sign == 0) __builtin_trap();
    if (va.sign == 0) return 0;
    int c = s1_bi_ucmp(va.limbs, va.len, vb.limbs, vb.len);
    if (c < 0) return want_rem ? s1_bi_from_mag(va.sign, va.limbs, va.len) : 0;
    uint32_t qcap = va.len;
    uint32_t rcap = vb.len + 2u;
    uint32_t qstk[16], rstk[16];
    uint32_t *q = qcap <= 16u ? qstk : (uint32_t *)malloc((size_t)qcap * sizeof(uint32_t));
    uint32_t *r = rcap <= 16u ? rstk : (uint32_t *)malloc((size_t)rcap * sizeof(uint32_t));
    if (q == NULL || r == NULL) s1_oom_abort("s1_bi_divmod_slow");
    uint32_t ql = 0u, rl = 0u;
    s1_bi_udivmod(va.limbs, va.len, vb.limbs, vb.len, q, &ql, r, &rl);
    int64_t res = want_rem
        ? s1_bi_from_mag(va.sign, r, rl)
        : s1_bi_from_mag(va.sign * vb.sign, q, ql);
    if (q != qstk) free(q);
    if (r != rstk) free(r);
    return res;
}

static S1_NOINLINE int64_t s1_bi_divmod_noinline(int64_t a, int64_t b, int want_rem) {
    if (s1_both_plain_i64(a, b) && __builtin_expect(b != 0 && !(a == INT64_MIN && b == -1), 1)) {
        return s1_bi_sanitize_i64(want_rem ? (a % b) : (a / b));
    }
    return s1_bi_divmod_slow(a, b, want_rem);
}

int64_t s1_int_div_slow(int64_t a, int64_t b) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u && b != 0 && !(a == INT64_MIN && b == -1), 1)) {
        return s1_bi_sanitize_i64(a / b);
    }
    return s1_bi_divmod_noinline(a, b, 0);
}
int64_t s1_int_mod_slow(int64_t a, int64_t b) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u && b != 0 && !(a == INT64_MIN && b == -1), 1)) {
        return s1_bi_sanitize_i64(a % b);
    }
    return s1_bi_divmod_noinline(a, b, 1);
}

static S1_NOINLINE int64_t s1_int_cmp_bi_slow(int64_t a, int64_t b, int64_t cc) {
    if (s1_both_plain_i64(a, b)) {
        switch (cc) {
            case 4:  return a == b ? 1 : 0; /* CC_E  */
            case 5:  return a != b ? 1 : 0; /* CC_NE */
            case 12: return a < b  ? 1 : 0; /* CC_L  */
            case 13: return a >= b ? 1 : 0; /* CC_GE */
            case 14: return a <= b ? 1 : 0; /* CC_LE */
            case 15: return a > b  ? 1 : 0; /* CC_G  */
            default: return 0;
        }
    }
    S1BiView va, vb;
    s1_bi_view(a, &va);
    s1_bi_view(b, &vb);
    int cmp;
    if (va.sign != vb.sign) {
        cmp = va.sign < vb.sign ? -1 : 1;
    } else if (va.sign == 0) {
        cmp = 0;
    } else {
        int uc = s1_bi_ucmp(va.limbs, va.len, vb.limbs, vb.len);
        cmp = va.sign > 0 ? uc : -uc;
    }
    switch (cc) {
        case 4:  return cmp == 0 ? 1 : 0; /* CC_E  */
        case 5:  return cmp != 0 ? 1 : 0; /* CC_NE */
        case 12: return cmp < 0  ? 1 : 0; /* CC_L  */
        case 13: return cmp >= 0 ? 1 : 0; /* CC_GE */
        case 14: return cmp <= 0 ? 1 : 0; /* CC_LE */
        case 15: return cmp > 0  ? 1 : 0; /* CC_G  */
        default: return 0;
    }
}

int64_t s1_int_cmp_slow(int64_t a, int64_t b, int64_t cc) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) {
        if (__builtin_expect(cc == 13, 1)) return a >= b ? 1 : 0;
        if (__builtin_expect(cc == 12, 1)) return a < b ? 1 : 0;
        if (cc == 4) return a == b ? 1 : 0;
        if (cc == 5) return a != b ? 1 : 0;
        if (cc == 14) return a <= b ? 1 : 0;
        if (cc == 15) return a > b ? 1 : 0;
        return 0;
    }
    return s1_int_cmp_bi_slow(a, b, cc);
}

static S1Str *s1_bi_to_s1str(const S1BigInt *bi) {
    uint32_t len = bi->len;
    uint32_t *tmp = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
    if (tmp == NULL) s1_oom_abort("s1_bi_to_s1str");
    memcpy(tmp, bi->limbs, (size_t)len * sizeof(uint32_t));
    size_t gcap = (size_t)len * 2u + 2u;
    uint32_t *groups = (uint32_t *)malloc(gcap * sizeof(uint32_t));
    if (groups == NULL) s1_oom_abort("s1_bi_to_s1str");
    size_t glen = 0u;
    while (len > 0u) {
        uint64_t rem = 0ULL;
        for (uint32_t i = len; i > 0u; --i) {
            uint64_t cur = (rem << 32) | (uint64_t)tmp[i - 1u];
            tmp[i - 1u] = (uint32_t)(cur / 1000000000ULL);
            rem = cur % 1000000000ULL;
        }
        while (len > 0u && tmp[len - 1u] == 0u) len -= 1u;
        groups[glen++] = (uint32_t)rem;
    }
    free(tmp);
    char head[16];
    int hlen = snprintf(head, sizeof(head), "%s%u", bi->sign < 0 ? "-" : "", glen > 0u ? groups[glen - 1u] : 0u);
    size_t total = (size_t)hlen + (glen > 1u ? (glen - 1u) * 9u : 0u);
    S1Str *out = s1_str_alloc_ascii((int64_t)total);
    memcpy(out->bytes, head, (size_t)hlen);
    size_t pos = (size_t)hlen;
    for (size_t i = glen > 1u ? glen - 1u : 0u; i > 0u; --i) {
        char chunk[16];
        snprintf(chunk, sizeof(chunk), "%09u", groups[i - 1u]);
        memcpy(out->bytes + pos, chunk, 9u);
        pos += 9u;
    }
    free(groups);
    return out;
}

int64_t s1_int_return_main(int64_t v) {
    S1BigInt *bi = s1_bi_lookup(v);
    if (bi == NULL) return v;
    int64_t iv = 0;
    if (s1_bi_fits_i64(bi, &iv)) {
        s1_rc_drop((int64_t)(uintptr_t)bi);
        return iv;
    }
    S1Str *s = s1_bi_to_s1str(bi);
    if (s->len > 0) {
        size_t nw = fwrite(s->bytes, 1u, (size_t)s->len, stdout);
        (void)nw;
    }
    fputc('\n', stdout);
    fflush(stdout);
    s1_rc_drop((int64_t)(uintptr_t)s);
    s1_rc_drop((int64_t)(uintptr_t)bi);
    exit(0);
}

int64_t s1_int_from_lit_str(int64_t str_ptr) {
    const S1Str *s = s1_as_str(str_ptr);
    if (s->len <= 0) return 0;
    int32_t sign = 1;
    int64_t pos = 0;
    if (s->bytes[0] == '-') { sign = -1; pos = 1; }
    uint32_t base = 10u;
    if (pos + 2 <= s->len && s->bytes[pos] == '0') {
        uint8_t c1 = s->bytes[pos + 1];
        if (c1 == 'x' || c1 == 'X') { base = 16u; pos += 2; }
        else if (c1 == 'b' || c1 == 'B') { base = 2u; pos += 2; }
        else if (c1 == 'o' || c1 == 'O') { base = 8u; pos += 2; }
    }
    uint32_t stk[16] = {0};
    uint32_t cap = 16u, len = 0u;
    uint32_t *limbs = stk;
    for (int64_t i = pos; i < s->len; ++i) {
        uint8_t c = s->bytes[i];
        if (c == '_') continue;
        uint32_t d = 99u;
        if (c >= '0' && c <= '9') d = (uint32_t)(c - '0');
        else if (c >= 'a' && c <= 'f') d = (uint32_t)(c - 'a' + 10);
        else if (c >= 'A' && c <= 'F') d = (uint32_t)(c - 'A' + 10);
        if (d >= base) continue;
        uint64_t carry = d;
        for (uint32_t k = 0u; k < len; ++k) {
            uint64_t cur = (uint64_t)limbs[k] * (uint64_t)base + carry;
            limbs[k] = (uint32_t)(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
        }
        if (carry != 0ULL) {
            if (len == cap) {
                uint32_t ncap = cap * 2u;
                uint32_t *nl = (uint32_t *)malloc((size_t)ncap * sizeof(uint32_t));
                if (!nl) s1_oom_abort("s1_int_from_lit_str");
                memcpy(nl, limbs, (size_t)len * sizeof(uint32_t));
                if (limbs != stk) free(limbs);
                limbs = nl;
                cap = ncap;
            }
            limbs[len++] = (uint32_t)carry;
        }
    }
    int64_t out = s1_bi_from_mag(sign, limbs, len);
    if (limbs != stk) free(limbs);
    return out;
}

int64_t s1_int_pow(int64_t base, int64_t exp) {
    if (s1_is_bi(exp)) {
        S1BiView ve;
        s1_bi_view(exp, &ve);
        if (ve.sign < 0) return 0;
        if (ve.sign == 0 || ve.len == 0u) return 1;
        if (!s1_is_bi(base)) {
            if (base == 0) return 0;
            if (base == 1) return 1;
            if (base == -1) return (ve.limbs[0] & 1u) != 0u ? -1 : 1;
        }
        int64_t ei = 0;
        S1BigInt *bie = s1_bi_lookup(exp);
        if (bie != NULL && s1_bi_fits_i64(bie, &ei) && ei >= 0) {
            exp = ei;
        } else {
            s1_rt_fatal("s1_int_pow", "exponent outside 64-bit range for |base| >= 2");
        }
    }
    if (exp < 0) return 0;
    if (exp == 0) return 1;
    if (!s1_is_bi(base)) {
        if (base == 0) return 0;
        if (base == 1) return 1;
        if (base == -1) return (exp & 1) != 0 ? -1 : 1;
    }
    int64_t r = 1;
    int64_t b = base;
    s1_int_dup(b);
    uint64_t e = (uint64_t)exp;
    while (e > 0u) {
        if (e & 1u) {
            int64_t nr = s1_int_mul_slow(r, b);
            s1_int_drop(r);
            r = nr;
        }
        e >>= 1u;
        if (e > 0u) {
            int64_t nb = s1_int_mul_slow(b, b);
            s1_int_drop(b);
            b = nb;
        }
    }
    s1_int_drop(b);
    return r;
}

static uint32_t s1_bi_to_twos(const S1BiView *v, uint32_t *out, uint32_t n) {
    if (v->sign >= 0) {
        for (uint32_t i = 0u; i < n; ++i) out[i] = i < v->len ? v->limbs[i] : 0u;
        return 0u;
    }
    uint64_t carry = 1ULL;
    for (uint32_t i = 0u; i < n; ++i) {
        uint32_t inv = ~(i < v->len ? v->limbs[i] : 0u);
        uint64_t sum = (uint64_t)inv + carry;
        out[i] = (uint32_t)(sum & 0xFFFFFFFFULL);
        carry = sum >> 32;
    }
    return 0xFFFFFFFFu;
}

static S1_NOINLINE int64_t s1_bi_bitop_slow(int64_t a, int64_t b, int op) {
    S1BiView va, vb;
    s1_bi_view(a, &va);
    s1_bi_view(b, &vb);
    uint32_t n = (va.len > vb.len ? va.len : vb.len) + 1u;
    uint32_t stk_a[32], stk_b[32], stk_r[32];
    uint32_t *ta = n <= 32u ? stk_a : (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
    uint32_t *tb = n <= 32u ? stk_b : (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
    uint32_t *tr = n <= 32u ? stk_r : (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
    if (!ta || !tb || !tr) s1_oom_abort("s1_bi_bitop_slow");
    uint32_t ea = s1_bi_to_twos(&va, ta, n);
    uint32_t eb = s1_bi_to_twos(&vb, tb, n);
    uint32_t er = op == 0 ? (ea & eb) : (op == 1 ? (ea | eb) : (ea ^ eb));
    for (uint32_t i = 0u; i < n; ++i) {
        tr[i] = op == 0 ? (ta[i] & tb[i]) : (op == 1 ? (ta[i] | tb[i]) : (ta[i] ^ tb[i]));
    }
    int32_t sign = 1;
    if (er != 0u) {
        sign = -1;
        uint64_t carry = 1ULL;
        for (uint32_t i = 0u; i < n; ++i) {
            uint64_t sum = (uint64_t)(~tr[i]) + carry;
            tr[i] = (uint32_t)(sum & 0xFFFFFFFFULL);
            carry = sum >> 32;
        }
    }
    int64_t out = s1_bi_from_mag(sign, tr, n);
    if (ta != stk_a) free(ta);
    if (tb != stk_b) free(tb);
    if (tr != stk_r) free(tr);
    return out;
}

static S1_NOINLINE int64_t s1_int_bitand_bi_slow(int64_t a, int64_t b) {
    S1BigInt *bia = s1_bi_lookup(a);
    S1BigInt *bib = s1_bi_lookup(b);
    if (bia == NULL && bib == NULL) return s1_bi_sanitize_i64(a & b);
    if (bia != NULL && bib == NULL && b >= 0) {
        uint64_t alo = (uint64_t)bia->limbs[0] | (bia->len >= 2u ? ((uint64_t)bia->limbs[1] << 32) : 0ULL);
        if (bia->sign < 0) alo = 0ULL - alo;
        return s1_bi_sanitize_i64((int64_t)(alo & (uint64_t)b));
    }
    if (bib != NULL && bia == NULL && a >= 0) {
        uint64_t blo = (uint64_t)bib->limbs[0] | (bib->len >= 2u ? ((uint64_t)bib->limbs[1] << 32) : 0ULL);
        if (bib->sign < 0) blo = 0ULL - blo;
        return s1_bi_sanitize_i64((int64_t)(blo & (uint64_t)a));
    }
    return s1_bi_bitop_slow(a, b, 0);
}

int64_t s1_int_bitand(int64_t a, int64_t b) {
#if S1_X86_64_GNU_ASM
    __asm__ goto("testb $3, %0\n\tjne %l[and_act]" : : "m"(g_s1_slow_flags) : "cc" : and_act);
    return s1_bi_sanitize_i64(a & b);
and_act:;
#else
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) return s1_bi_sanitize_i64(a & b);
#endif
    if (__builtin_expect(g_s1_slow_flags == 2u, 1)) {
        if (__builtin_expect(a == g_bi_slot1_handle && (uint64_t)b < S1_BI_TAG_VAL, 1)) {
            if (__builtin_expect(g_bi_slot1 != NULL, 1)) {
                return (int64_t)(g_bi_slot1_lo & (uint64_t)b);
            }
        }
        if (!s1_val_has_bi_tag(a) && !s1_val_has_bi_tag(b)) return s1_bi_sanitize_i64(a & b);
    }
    return s1_int_bitand_bi_slow(a, b);
}

static S1_NOINLINE int64_t s1_int_bitor_bi_slow(int64_t a, int64_t b) {
    if (!s1_is_bi(a) && !s1_is_bi(b)) return s1_bi_sanitize_i64(a | b);
    return s1_bi_bitop_slow(a, b, 1);
}

int64_t s1_int_bitor(int64_t a, int64_t b) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) return s1_bi_sanitize_i64(a | b);
    if (s1_both_plain_i64(a, b)) return s1_bi_sanitize_i64(a | b);
    return s1_int_bitor_bi_slow(a, b);
}

static S1_NOINLINE int64_t s1_int_bitxor_bi_slow(int64_t a, int64_t b) {
    if (!s1_is_bi(a) && !s1_is_bi(b)) return s1_bi_sanitize_i64(a ^ b);
    return s1_bi_bitop_slow(a, b, 2);
}

int64_t s1_int_bitxor(int64_t a, int64_t b) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) return s1_bi_sanitize_i64(a ^ b);
    if (s1_both_plain_i64(a, b)) return s1_bi_sanitize_i64(a ^ b);
    return s1_int_bitxor_bi_slow(a, b);
}

int64_t s1_int_shr(int64_t a, int64_t b);

static S1_NOINLINE int64_t s1_int_shl_bi_slow(int64_t a, int64_t b) {
    if (b == 0 || a == 0) { if (s1_is_bi(a)) { s1_int_dup(a); return a; } return s1_bi_sanitize_i64(a); }
    if (s1_is_bi(b)) {
        S1BiView vb;
        s1_bi_view(b, &vb);
        if (vb.sign == 0) { if (s1_is_bi(a)) { s1_int_dup(a); return a; } return s1_bi_sanitize_i64(a); }
        if (vb.sign < 0) {
            S1BiView va0;
            s1_bi_view(a, &va0);
            return va0.sign < 0 ? -1 : 0;
        }
        s1_rt_fatal("s1_int_shl", "left shift count exceeds maximum supported bit width (1048576)");
    }
    if (b < 0) {
        if (b == INT64_MIN) {
            S1BiView va0;
            s1_bi_view(a, &va0);
            return va0.sign < 0 ? -1 : 0;
        }
        return s1_int_shr(a, -b);
    }
    if (!s1_is_bi(a) && b < 63) {
        uint64_t u = (uint64_t)a << (unsigned)b;
        int64_t r = (int64_t)u;
        if ((r >> (unsigned)b) == a) return s1_bi_sanitize_i64(r);
    }
    if (b > 1048576) {
        s1_rt_fatal("s1_int_shl", "left shift count exceeds maximum supported bit width (1048576)");
    }
    S1BiView va;
    s1_bi_view(a, &va);
    if (va.sign == 0) return 0;
    uint32_t wshift = (uint32_t)((uint64_t)b >> 5);
    uint32_t bshift = (uint32_t)((uint64_t)b & 31u);
    uint32_t n = va.len + wshift + (bshift != 0u ? 1u : 0u);
    uint32_t stk[32];
    uint32_t *out = n <= 32u ? stk : (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
    if (!out) s1_oom_abort("s1_int_shl_bi_slow");
    memset(out, 0, (size_t)n * sizeof(uint32_t));
    uint32_t carry = 0u;
    for (uint32_t i = 0u; i < va.len; ++i) {
        uint32_t v = va.limbs[i];
        out[i + wshift] = bshift == 0u ? v : ((v << bshift) | carry);
        carry = bshift == 0u ? 0u : (v >> (32u - bshift));
    }
    if (bshift != 0u) out[va.len + wshift] = carry;
    int64_t res = s1_bi_from_mag(va.sign, out, n);
    if (out != stk) free(out);
    return res;
}

int64_t s1_int_shl(int64_t a, int64_t b) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) {
        if (b == 0 || a == 0) return s1_bi_sanitize_i64(a);
        if (__builtin_expect((uint64_t)b < 63u, 1)) {
            uint64_t u = (uint64_t)a << (unsigned)b;
            int64_t r = (int64_t)u;
            if (__builtin_expect((r >> (unsigned)b) == a, 1)) return s1_bi_sanitize_i64(r);
        }
    }
    return s1_int_shl_bi_slow(a, b);
}

static S1_NOINLINE int64_t s1_int_shr_bi_slow(int64_t a, int64_t b) {
    if (s1_both_plain_i64(a, b)) {
        if (b == 0 || a == 0) return s1_bi_sanitize_i64(a);
        if (b < 0) {
            if (b == INT64_MIN) s1_rt_fatal("s1_int_shr", "negative shift count exceeds maximum supported bit width (1048576)");
            return s1_int_shl(a, -b);
        }
        if (b >= 63) return a < 0 ? -1 : 0;
        return s1_bi_sanitize_i64(a >> (unsigned)b);
    }
    if (b == 0 || a == 0) { if (s1_is_bi(a)) { s1_int_dup(a); return a; } return s1_bi_sanitize_i64(a); }
    if (s1_is_bi(b)) {
        S1BiView vb;
        s1_bi_view(b, &vb);
        if (vb.sign == 0) { if (s1_is_bi(a)) { s1_int_dup(a); return a; } return s1_bi_sanitize_i64(a); }
        if (vb.sign < 0) {
            s1_rt_fatal("s1_int_shr", "negative shift count exceeds maximum supported bit width (1048576)");
        }
        S1BiView va0;
        s1_bi_view(a, &va0);
        return va0.sign < 0 ? -1 : 0;
    }
    if (b < 0) {
        if (b == INT64_MIN) s1_rt_fatal("s1_int_shr", "negative shift count exceeds maximum supported bit width (1048576)");
        return s1_int_shl(a, -b);
    }
    S1BigInt *bia = s1_bi_lookup(a);
    if (bia == NULL) {
        if (b >= 63) return a < 0 ? -1 : 0;
        return s1_bi_sanitize_i64(a >> (unsigned)b);
    }
#if defined(__SIZEOF_INT128__)
    if (bia->sign > 0 && bia->len <= 4u && b < 128) {
        uint64_t lo = (uint64_t)bia->limbs[0] | (bia->len >= 2u ? ((uint64_t)bia->limbs[1] << 32) : 0ULL);
        uint64_t hi = (bia->len >= 3u ? (uint64_t)bia->limbs[2] : 0ULL)
                    | (bia->len == 4u ? ((uint64_t)bia->limbs[3] << 32) : 0ULL);
        s1_u128 sh = (lo | ((s1_u128)hi << 64)) >> (unsigned)b;
        if (sh <= (s1_u128)INT64_MAX) return s1_bi_sanitize_i64((int64_t)sh);
        return s1_bi_from_i128_overflow((s1_i128)sh);
    }
#endif
    S1BiView va;
    s1_bi_view(a, &va);
    if (va.sign == 0) return 0;
    uint64_t wshift64 = (uint64_t)b >> 5;
    if (wshift64 >= (uint64_t)va.len) return va.sign < 0 ? -1 : 0;
    uint32_t wshift = (uint32_t)wshift64;
    uint32_t bshift = (uint32_t)((uint64_t)b & 31u);
    int dropped_nz = 0;
    for (uint32_t i = 0u; i < wshift && i < va.len; ++i) {
        if (va.limbs[i] != 0u) { dropped_nz = 1; break; }
    }
    if (!dropped_nz && bshift != 0u && wshift < va.len) {
        if ((va.limbs[wshift] & ((1u << bshift) - 1u)) != 0u) dropped_nz = 1;
    }
    if (wshift >= va.len) return va.sign < 0 ? -1 : 0;
    uint32_t n = va.len - wshift;
    uint32_t stk[32];
    uint32_t *out = (n + 1u) <= 32u ? stk : (uint32_t *)malloc((size_t)(n + 1u) * sizeof(uint32_t));
    if (!out) s1_oom_abort("s1_int_shr_bi_slow");
    for (uint32_t i = 0u; i < n; ++i) {
        uint32_t lo = va.limbs[i + wshift] >> bshift;
        uint32_t hi = (bshift != 0u && (i + wshift + 1u) < va.len)
            ? (va.limbs[i + wshift + 1u] << (32u - bshift)) : 0u;
        out[i] = lo | hi;
    }
    out[n] = 0u;
    if (va.sign < 0 && dropped_nz) {
        uint64_t carry = 1ULL;
        for (uint32_t i = 0u; i <= n && carry != 0ULL; ++i) {
            uint64_t s = (uint64_t)out[i] + carry;
            out[i] = (uint32_t)(s & 0xFFFFFFFFULL);
            carry = s >> 32;
        }
    }
    int64_t res = s1_bi_from_mag(va.sign, out, n + 1u);
    if (out != stk) free(out);
    return res;
}

int64_t s1_int_shr(int64_t a, int64_t b) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) {
        if (__builtin_expect((uint64_t)b < 63u, 1)) return s1_bi_sanitize_i64(a >> (unsigned)b);
        if (b >= 63) return a < 0 ? -1 : 0;
    }
    return s1_int_shr_bi_slow(a, b);
}

static S1_NOINLINE int64_t s1_math_ctz_slow(int64_t x) {
    if (s1_is_bi(x)) {
        S1BiView v;
        s1_bi_view(x, &v);
        for (uint32_t i = 0u; i < v.len; ++i) {
            if (v.limbs[i] != 0u) return (int64_t)i * 32 + (int64_t)__builtin_ctz(v.limbs[i]);
        }
        return 64;
    }
    if (x == 0) return 64;
    return (int64_t)__builtin_ctzll((uint64_t)x);
}

int64_t s1_math_ctz(int64_t x) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) {
        return __builtin_expect(x != 0, 1) ? (int64_t)__builtin_ctzll((uint64_t)x) : 64;
    }
    return s1_math_ctz_slow(x);
}

static S1_NOINLINE int64_t s1_math_clz_slow(int64_t x) {
    if (x == 0) return 64;
    S1BigInt *bi = s1_bi_lookup(x);
    if (bi != NULL) {
        int64_t iv = 0;
        if (s1_bi_fits_i64(bi, &iv)) {
            return iv == 0 ? 64 : (int64_t)__builtin_clzll((uint64_t)iv);
        }
        return 0;
    }
    return (int64_t)__builtin_clzll((uint64_t)x);
}

int64_t s1_math_clz(int64_t x) {
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) {
        return __builtin_expect(x != 0, 1) ? (int64_t)__builtin_clzll((uint64_t)x) : 64;
    }
    return s1_math_clz_slow(x);
}

#if defined(__x86_64__) && !defined(__POPCNT__) && (defined(__GNUC__) || defined(__clang__))
static int64_t __attribute__((noinline, target("popcnt"))) s1_popcnt64_hw(uint64_t u) {
    return (int64_t)__builtin_popcountll(u);
}

static inline int64_t s1_popcnt64_swar(uint64_t u) {
    u -= (u >> 1) & 0x5555555555555555ULL;
    u = (u & 0x3333333333333333ULL) + ((u >> 2) & 0x3333333333333333ULL);
    u = (u + (u >> 4)) & 0x0F0F0F0F0F0F0F0FULL;
    return (int64_t)((u * 0x0101010101010101ULL) >> 56);
}
#endif

static S1_NOINLINE int64_t s1_math_popcnt_slow(int64_t x) {
    if (__builtin_expect(g_s1_rt_strict < 0, 0)) s1_rt_strict_init_slow();
    S1BigInt *bi = s1_bi_lookup(x);
    if (bi != NULL) {
        int64_t iv = 0;
        if (s1_bi_fits_i64(bi, &iv)) {
            x = iv;
        } else {
            int64_t total = 0;
            for (uint32_t i = 0u; i < bi->len; ++i) total += (int64_t)__builtin_popcount(bi->limbs[i]);
            return total;
        }
    }
#if defined(__x86_64__) && !defined(__POPCNT__) && (defined(__GNUC__) || defined(__clang__))
    if (g_s1_cpu_popcnt != 0u) return s1_popcnt64_hw((uint64_t)x);
    return s1_popcnt64_swar((uint64_t)x);
#else
    return (int64_t)__builtin_popcountll((uint64_t)x);
#endif
}

int64_t s1_math_popcnt(int64_t x) {
#if defined(__x86_64__) && !defined(__POPCNT__) && (defined(__GNUC__) || defined(__clang__))
    if (__builtin_expect(g_s1_popcnt_fast != 0u, 1)) return s1_popcnt64_hw((uint64_t)x);
#else
    if (__builtin_expect((g_s1_slow_flags & 3u) == 0u, 1)) {
        return (int64_t)__builtin_popcountll((uint64_t)x);
    }
#endif
    return s1_math_popcnt_slow(x);
}

int64_t s1_arr_contains(int64_t arr_ptr, int64_t val, int64_t mode) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    uint32_t erc = s1_arr_elem_rc(a);
    int b_rc = (mode == S1_EQ_MODE_F64) ? 0 : (int)erc;
    for (int64_t i = 0; i < a->len; ++i) {
        if (s1_elem_eq_typed_rc(s1_arr_at(a, i), val, mode, (int)erc, b_rc)) return 1;
    }
    return 0;
}

int64_t s1_clock_now(void) {
#if defined(_WIN32)
    LARGE_INTEGER li_freq;
    LARGE_INTEGER li_cnt;
    if (!QueryPerformanceFrequency(&li_freq) || li_freq.QuadPart <= 0) return 0;
    if (!QueryPerformanceCounter(&li_cnt) || li_cnt.QuadPart <= 0) return 0;
    uint64_t ticks = (uint64_t)li_cnt.QuadPart;
    uint64_t freq = (uint64_t)li_freq.QuadPart;
    uint64_t sec = ticks / freq;
    uint64_t rem = ticks % freq;
#if defined(__SIZEOF_INT128__)
    uint64_t sub_ns = (uint64_t)(((s1_u128)rem * 1000000000ULL) / freq);
#else
    uint64_t sub_ns;
    if (freq <= 18000000000ULL) {
        sub_ns = (rem * 1000000000ULL) / freq;
    } else {
        uint64_t r1 = rem * 1000ULL;
        uint64_t q1 = r1 / freq;
        uint64_t m1 = r1 % freq;
        sub_ns = q1 * 1000000ULL + (m1 * 1000000ULL) / freq;
    }
#endif
    return (int64_t)(sec * 1000000000ULL + sub_ns);
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
#endif
}

int64_t s1_clock_wall_ns(void) {
#if defined(_WIN32)
    FILETIME ft;
    GetSystemTimeAsFileTime(&ft);
    uint64_t ticks100ns = ((uint64_t)ft.dwHighDateTime << 32) | (uint64_t)ft.dwLowDateTime;
    const uint64_t WIN32_TO_UNIX_EPOCH_100NS = 116444736000000000ULL;
    if (ticks100ns < WIN32_TO_UNIX_EPOCH_100NS) return 0;
    return (int64_t)((ticks100ns - WIN32_TO_UNIX_EPOCH_100NS) * 100ULL);
#else
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
#endif
}

/* --- 7. Higher-Order Array Methods & Standard Math Builtins --- */
typedef int64_t (*S1Clo1)(int64_t env, int64_t a0);
typedef int64_t (*S1Clo2)(int64_t env, int64_t a0, int64_t a1);

static inline int s1_clo_env_is_rc(int64_t clo_ptr) {
    if (clo_ptr == 0) return 0;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)clo_ptr);
    if (s1_hdr_kind(h) != S1_KIND_PAIR) return 0;
    uint32_t aux = s1_hdr_aux(h);
    return aux == S1_PAIR_W1_RC || aux == S1_PAIR_BOTH_RC;
}

int64_t s1_arr_map_rc(int64_t arr_ptr, int64_t clo_ptr, int64_t out_rc) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t in_rc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, in_rc);
        out = s1_arr_push_rc(out, fn(env, el), out_rc);
    }
    return out;
}

int64_t s1_arr_map(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    return s1_arr_map_rc(arr_ptr, clo_ptr, (int64_t)s1_arr_elem_rc(a));
}

int64_t s1_arr_where(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        if (fn(env, el) != 0) {
            s1_dup_elem(el, erc);
            out = s1_arr_push_rc(out, el, (int64_t)erc);
        }
    }
    return out;
}

int64_t s1_arr_any(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        if (fn(env, el) != 0) return 1;
    }
    return 0;
}

int64_t s1_arr_all(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        if (fn(env, el) == 0) return 0;
    }
    return 1;
}

int64_t s1_arr_none(int64_t arr_ptr, int64_t clo_ptr) {
    return s1_arr_any(arr_ptr, clo_ptr) == 0 ? 1 : 0;
}

S1Word s1_arr_only(int64_t arr_ptr, int64_t empty_tag, int64_t multi_tag) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 0) { S1Word w = {empty_tag, 0}; return w; }
    if (a->len > 1) { S1Word w = {multi_tag, 0}; return w; }
    int64_t el = s1_arr_at(a, 0);
    s1_dup_elem(el, s1_arr_elem_rc(a));
    S1Word w = {0, el};
    return w;
}

S1Word s1_arr_find(int64_t arr_ptr, int64_t clo_ptr, int64_t none_tag) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        if (fn(env, el) != 0) {
            s1_dup_elem(el, erc);
            S1Word w = {0, el};
            return w;
        }
    }
    S1Word w = {none_tag, 0};
    return w;
}

S1Word s1_arr_find_last(int64_t arr_ptr, int64_t clo_ptr, int64_t none_tag) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    for (int64_t i = a->len - 1; i >= 0; --i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        if (fn(env, el) != 0) {
            s1_dup_elem(el, erc);
            S1Word w = {0, el};
            return w;
        }
    }
    S1Word w = {none_tag, 0};
    return w;
}

S1Word s1_arr_find_key(int64_t arr_ptr, int64_t clo_ptr, int64_t none_tag) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        if (fn(env, el) != 0) {
            S1Word w = {0, i};
            return w;
        }
    }
    S1Word w = {none_tag, 0};
    return w;
}

S1Word s1_arr_find_entry(int64_t arr_ptr, int64_t clo_ptr, int64_t none_tag) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        if (fn(env, el) != 0) {
            s1_dup_elem(el, erc);
            int64_t tup = s1_box_alloc(2, erc ? 2 : 0);
            int64_t *ws = (int64_t *)(uintptr_t)tup;
            ws[0] = i;
            ws[1] = el;
            S1Word w = {0, tup};
            return w;
        }
    }
    S1Word w = {none_tag, 0};
    return w;
}

int64_t s1_arr_count_pred(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t cnt = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        if (fn(env, el) != 0) cnt++;
    }
    return cnt;
}

int64_t s1_arr_flat_map(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        int64_t sub_ptr = fn(env, el);
        const S1Arr *sub = sub_ptr != 0 ? (const S1Arr *)(uintptr_t)sub_ptr : g_empty_arr_ptr;
        uint32_t sub_erc = s1_arr_elem_rc(sub);
        for (int64_t j = 0; j < sub->len; ++j) {
            int64_t sel = s1_arr_at(sub, j);
            s1_dup_elem(sel, sub_erc);
            out = s1_arr_push_rc(out, sel, (int64_t)sub_erc);
        }
        if (sub_ptr != 0) s1_rc_drop(sub_ptr);
    }
    return out;
}

int64_t s1_arr_foldl(int64_t arr_ptr, int64_t init, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t acc = init; /* init is OWNED by foldl */
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        acc = fn(env, acc, el);
    }
    return acc;
}

int64_t s1_arr_scan_rc(int64_t arr_ptr, int64_t init, int64_t clo_ptr, int64_t acc_rc) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t acc = init;
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        acc = fn(env, acc, el);
        s1_dup_elem(acc, (uint32_t)acc_rc);
        out = s1_arr_push_rc(out, acc, acc_rc);
    }
    s1_drop_elem(acc, (uint32_t)acc_rc);
    return out;
}

int64_t s1_arr_scan(int64_t arr_ptr, int64_t init, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    return s1_arr_scan_rc(arr_ptr, init, clo_ptr, (int64_t)s1_arr_elem_rc(a));
}

/* Self-contained IEEE-754 double math (zero <math.h>, zero -lm link dependency). */
S1_INLINE uint64_t s1_dbl_to_u64(double x) {
    uint64_t u = 0ULL;
    memcpy(&u, &x, sizeof(u));
    return u;
}
S1_INLINE double s1_u64_to_dbl(uint64_t u) {
    double x = 0.0;
    memcpy(&x, &u, sizeof(x));
    return x;
}
S1_INLINE int s1_f64_signbit(double x) {
    uint64_t u = s1_dbl_to_u64(x);
    if ((u & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) return 0;
    return (int)(u >> 63);
}
S1_INLINE int s1_f64_isnan(double x) {
    return (s1_dbl_to_u64(x) & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL;
}
S1_INLINE int s1_f64_isinf(double x) {
    return (s1_dbl_to_u64(x) & 0x7FFFFFFFFFFFFFFFULL) == 0x7FF0000000000000ULL;
}
S1_INLINE double s1_f64_fabs_bits(double x) {
    return s1_u64_to_dbl(s1_dbl_to_u64(x) & 0x7FFFFFFFFFFFFFFFULL);
}

double s1_f64_floor(double x) {
    if (s1_f64_isnan(x) || x == 0.0 || x >= 4503599627370496.0 || x <= -4503599627370496.0) return x;
    int64_t i = (int64_t)x;
    return (double)(x < (double)i ? i - 1 : i);
}
double s1_f64_ceil(double x) {
    if (s1_f64_isnan(x) || x == 0.0 || x >= 4503599627370496.0 || x <= -4503599627370496.0) return x;
    int64_t i = (int64_t)x;
    double r = (double)(x > (double)i ? i + 1 : i);
    return (r == 0.0 && x < 0.0) ? -0.0 : r;
}
double s1_f64_round(double x) {
    if (s1_f64_isnan(x) || x == 0.0 || x >= 4503599627370496.0 || x <= -4503599627370496.0) return x;
    double fl = s1_f64_floor(x);
    double d = x - fl;
    double r = (d > 0.5 || (d == 0.5 && ((((uint64_t)(int64_t)fl) & 1ULL) != 0ULL))) ? (fl + 1.0) : fl;
    if (r == 0.0) return s1_u64_to_dbl(s1_dbl_to_u64(x) & (1ULL << 63));
    return r;
}
double s1_f64_round_away(double x) {
    if (s1_f64_isnan(x) || x == 0.0 || x >= 4503599627370496.0 || x <= -4503599627370496.0) return x;
    if (x > 0.0) {
        double fl = s1_f64_floor(x);
        return (x - fl >= 0.5) ? (fl + 1.0) : fl;
    }
    double ce = s1_f64_ceil(x);
    double r = (ce - x >= 0.5) ? (ce - 1.0) : ce;
    return (r == 0.0) ? s1_u64_to_dbl(1ULL << 63) : r;
}
/* Portable FMA-immune double-double helpers for <= 1 ULP pow/log/exp/expm1/sinh/tanh (C20, zero -lm). */
typedef struct { double hi, lo; } S1DD;
static inline S1DD s1_dd_two_sum(double a, double b) {
    double s = a + b;
    double v = s - a;
    double e = (a - (s - v)) + (b - v);
    S1DD r = {s, e};
    return r;
}
static inline S1DD s1_dd_quick_two_sum(double a, double b) {
    double s = a + b;
    double e = b - (s - a);
    S1DD r = {s, e};
    return r;
}
static inline double s1_dd_hi26(double x) {
    return s1_u64_to_dbl(s1_dbl_to_u64(x) & 0xFFFFFFFFF8000000ULL);
}
static inline S1DD s1_dd_two_prod(double a, double b) {
    double p = a * b;
    double ah = s1_dd_hi26(a), al = a - ah;
    double bh = s1_dd_hi26(b), bl = b - bh;
    double err = ((ah * bh - p) + ah * bl + al * bh) + al * bl;
    S1DD r = {p, err};
    return r;
}
static inline S1DD s1_dd_add(S1DD a, S1DD b) {
    S1DD s = s1_dd_two_sum(a.hi, b.hi);
    S1DD t = s1_dd_two_sum(a.lo, b.lo);
    s.lo += t.hi;
    s = s1_dd_quick_two_sum(s.hi, s.lo);
    s.lo += t.lo;
    return s1_dd_quick_two_sum(s.hi, s.lo);
}
static inline S1DD s1_dd_mul(S1DD a, S1DD b) {
    S1DD p = s1_dd_two_prod(a.hi, b.hi);
    p.lo += a.hi * b.lo + a.lo * b.hi;
    return s1_dd_quick_two_sum(p.hi, p.lo);
}
static inline S1DD s1_dd_div_d(S1DD a, double b) {
    double q0 = a.hi / b;
    S1DD p = s1_dd_two_prod(q0, b);
    double r = ((a.hi - p.hi) - p.lo) + a.lo;
    return s1_dd_quick_two_sum(q0, r / b);
}
static double s1_f64_exp_dd(double z_hi, double z_lo) {
    if (__builtin_expect(z_hi > 710.0, 0)) return s1_f64_pos_inf();
    if (__builtin_expect(z_hi < -746.0, 0)) return 0.0;
    const double INV_LN2 = 1.44269504088896340736;
    const double LN2_HI  = 0x1.62e42fefa39efp-1;
    const double LN2_LO  = 0x1.abc9e3b39803fp-56;
    double kd = z_hi * INV_LN2;
    int64_t k = (int64_t)(kd >= 0.0 ? (kd + 0.5) : (kd - 0.5));
    double dk = (double)k;
    S1DD kln2 = s1_dd_two_prod(dk, LN2_HI);
    kln2.lo += dk * LN2_LO;
    kln2 = s1_dd_quick_two_sum(kln2.hi, kln2.lo);
    S1DD neg_kln2 = {-kln2.hi, -kln2.lo};
    S1DD r = s1_dd_add(s1_dd_two_sum(z_hi, z_lo), neg_kln2);
    double rh = r.hi;
    double p = 1.6059043836821613341e-10;
    p = 2.0876756987868100187e-09 + rh * p;
    p = 2.5052108385441720224e-08 + rh * p;
    p = 2.7557319223985888276e-07 + rh * p;
    p = 2.7557319223985892511e-06 + rh * p;
    p = 2.4801587301587301566e-05 + rh * p;
    p = 0.00019841269841269841253 + rh * p;
    p = 0.0013888888888888889419 + rh * p;
    p = 0.0083333333333333332177 + rh * p;
    p = 0.041666666666666664354 + rh * p;
    p = 0.16666666666666665741 + rh * p;
    p = 0.5 + rh * p;
    double poly = (rh * rh) * p + r.lo * (1.0 + rh + 0.5 * rh * rh);
    S1DD t = s1_dd_two_sum(1.0, rh);
    double sum = t.hi + (t.lo + poly);
    if (__builtin_expect(k < -1022 || k > 1023, 0)) {
        int64_t k1 = k / 2, k2 = k - k1;
        double s1 = s1_u64_to_dbl((uint64_t)(k1 + 1023) << 52);
        double s2 = s1_u64_to_dbl((uint64_t)(k2 + 1023) << 52);
        return (sum * s1) * s2;
    }
    return sum * s1_u64_to_dbl((uint64_t)(k + 1023) << 52);
}
static S1DD s1_f64_log_dd(double x) {
    uint64_t bits = s1_dbl_to_u64(x);
    uint64_t exp_raw = (bits >> 52) & 0x7FFu;
    int64_t e = 0;
    if (exp_raw == 0u) {
        /* Normalize IEEE-754 subnormals before extracting exponent and mantissa. */
        x *= 0x1p54;
        bits = s1_dbl_to_u64(x);
        exp_raw = (bits >> 52) & 0x7FFu;
        e = (int64_t)exp_raw - 1023 - 54;
    } else {
        e = (int64_t)exp_raw - 1023;
    }
    bits = (bits & 0x000FFFFFFFFFFFFFULL) | (1023ULL << 52);
    double m = s1_u64_to_dbl(bits);
    if (m > 1.4142135623730950488) {
        m *= 0.5;
        e += 1;
    }
    double f = m - 1.0;
    S1DD u = s1_dd_two_sum(2.0, f);
    double s0 = f / u.hi;
    S1DD sp = s1_dd_two_prod(s0, u.hi);
    double srem = ((f - sp.hi) - sp.lo) - s0 * u.lo;
    S1DD s = s1_dd_quick_two_sum(s0, srem / u.hi);
    S1DD s2 = s1_dd_mul(s, s);
    S1DD term = s, sum = s;
    for (int k = 3; k <= 9; k += 2) {
        term = s1_dd_mul(term, s2);
        sum = s1_dd_add(sum, s1_dd_div_d(term, (double)k));
    }
    double ts = term.hi * s2.hi, tail = 0.0;
    for (int k = 11; k <= 29; k += 2) {
        tail += ts / (double)k;
        ts *= s2.hi;
    }
    S1DD tail_dd = {tail, 0.0};
    sum = s1_dd_add(sum, tail_dd);
    sum.hi *= 2.0;
    sum.lo *= 2.0;
    if (e == 0) return sum;
    const double LN2_HI = 0x1.62e42fefa39efp-1;
    const double LN2_LO = 0x1.abc9e3b39803fp-56;
    double de = (double)e;
    S1DD eln2 = s1_dd_two_prod(de, LN2_HI);
    eln2.lo += de * LN2_LO;
    eln2 = s1_dd_quick_two_sum(eln2.hi, eln2.lo);
    return s1_dd_add(eln2, sum);
}
double s1_f64_exp(double x) {
    if (__builtin_expect(s1_f64_isnan(x), 0)) return s1_f64_qnan();
    if (__builtin_expect(x > 0x1.62e42fefa39efp+9, 0)) return s1_f64_pos_inf();
    if (__builtin_expect(x < -745.2, 0)) return 0.0;
    return s1_f64_exp_dd(x, 0.0);
}
double s1_f64_log(double x) {
    if (s1_f64_isnan(x)) return s1_f64_qnan();
    if (x <= 0.0) return (x == 0.0) ? s1_f64_neg_inf() : s1_f64_qnan();
    if (s1_f64_isinf(x)) return s1_f64_pos_inf();
    if (x == 1.0) return 0.0;
    return s1_f64_log_dd(x).hi;
}
double s1_f64_expm1(double x) {
    if (s1_f64_isnan(x)) return s1_f64_qnan();
    if (x == 0.0) return x;
    if (x > 0x1.62e42fefa39efp+9) return s1_f64_pos_inf();
    if (x < -37.5) return -1.0;
    double ax = s1_f64_fabs_bits(x);
    if (ax < 0x1p-54) return x;
    if (ax <= 0.75) {
        double p = 1.0 / 6402373705728000.0;
        p = (1.0 / 355687428096000.0) + x * p;
        p = (1.0 / 20922789888000.0) + x * p;
        p = (1.0 / 1307674368000.0) + x * p;
        p = (1.0 / 87178291200.0) + x * p;
        p = (1.0 / 6227020800.0) + x * p;
        p = (1.0 / 479001600.0) + x * p;
        p = (1.0 / 39916800.0) + x * p;
        p = (1.0 / 3628800.0) + x * p;
        p = (1.0 / 362880.0) + x * p;
        p = (1.0 / 40320.0) + x * p;
        p = (1.0 / 5040.0) + x * p;
        p = (1.0 / 720.0) + x * p;
        p = (1.0 / 120.0) + x * p;
        p = (1.0 / 24.0) + x * p;
        p = (1.0 / 6.0) + x * p;
        S1DD x2 = s1_dd_two_prod(x, x);
        S1DD s = s1_dd_two_sum(x, 0.5 * x2.hi);
        return s.hi + (s.lo + 0.5 * x2.lo + (x * x2.hi) * p);
    }
    return s1_f64_exp_dd(x, 0.0) - 1.0;
}
double s1_f64_log1p(double x) {
    if (s1_f64_isnan(x) || x < -1.0) return s1_f64_qnan();
    if (x == -1.0) return s1_f64_neg_inf();
    if (x == 0.0) return x;
    if (s1_f64_isinf(x)) return s1_f64_pos_inf();
    double ax = s1_f64_fabs_bits(x);
    if (ax < 0x1p-54) return x;
    if (ax <= 0.3) {
        double y = x / (2.0 + x);
        double y2 = y * y;
        double term = y * y2;
        double r = 0.0;
        for (int i = 3; i <= 19; i += 2) { r += term / (double)i; term *= y2; }
        return x + (2.0 * r - x * y);
    }
    if (x > 0x1p53) return s1_f64_log(x);
    double u = 1.0 + x;
    double c = (ax >= 1.0) ? (1.0 - (u - x)) : (x - (u - 1.0));
    return s1_f64_log(u) + c / u;
}
/* Pure bit-level integer & parity check on IEEE-754 double (zero float-to-int cast UB):
 * returns 0 if non-integer/non-finite, 1 if odd integer, 2 if even integer. */
static int s1_f64_int_parity(double y) {
    uint64_t u = s1_dbl_to_u64(y) & 0x7FFFFFFFFFFFFFFFULL;
    if (u == 0ULL) return 2;
    int exp = (int)(u >> 52) - 1023;
    if (exp == 1024 || exp < 0) return 0;
    if (exp >= 53) return 2;
    if (exp == 52) return (u & 1ULL) ? 1 : 2;
    int frac_bits = 52 - exp;
    uint64_t frac_mask = (1ULL << frac_bits) - 1ULL;
    if ((u & frac_mask) != 0ULL) return 0;
    if (exp == 0) return 1;
    return ((u >> frac_bits) & 1ULL) ? 1 : 2;
}
double s1_f64_pow(double base, double exp) {
    if (exp == 0.0 || base == 1.0) return 1.0;
    if (s1_f64_isnan(base) || s1_f64_isnan(exp)) return s1_f64_qnan();
    int y_par = s1_f64_int_parity(exp);
    if (base == -1.0 && s1_f64_isinf(exp)) return 1.0;
    if (base == 0.0) {
        int bneg = s1_f64_signbit(base);
        if (exp > 0.0) return (bneg && y_par == 1) ? -0.0 : 0.0;
        return (bneg && y_par == 1) ? s1_f64_neg_inf() : s1_f64_pos_inf();
    }
    if (s1_f64_isinf(exp)) {
        double ab = s1_f64_fabs_bits(base);
        if (exp > 0.0) return ab > 1.0 ? s1_f64_pos_inf() : 0.0;
        return ab < 1.0 ? s1_f64_pos_inf() : 0.0;
    }
    if (s1_f64_isinf(base)) {
        if (base > 0.0) return exp > 0.0 ? s1_f64_pos_inf() : 0.0;
        if (exp > 0.0) return (y_par == 1) ? s1_f64_neg_inf() : s1_f64_pos_inf();
        return (y_par == 1) ? -0.0 : 0.0;
    }
    if (base < 0.0 && y_par == 0) return s1_f64_qnan();
    if (base == -1.0) return (y_par == 1) ? -1.0 : 1.0;
    if (exp == 1.0) return base;
    if (exp == 2.0) return base * base;
    if (exp == -1.0) return 1.0 / base;
    int neg_out = (base < 0.0 && y_par == 1);
    double ab = s1_f64_fabs_bits(base);
    double ay = s1_f64_fabs_bits(exp);
    if (ay < 0x1p-65) return neg_out ? -1.0 : 1.0;
    if (ay > 0x1p65) {
        int ov = (ab > 1.0 && exp > 0.0) || (ab < 1.0 && exp < 0.0);
        double mag = ov ? s1_f64_pos_inf() : 0.0;
        return neg_out ? -mag : mag;
    }
    S1DD lx = s1_f64_log_dd(ab);
    S1DD p = s1_dd_two_prod(lx.hi, exp);
    S1DD lo_term = {lx.lo * exp, 0.0};
    S1DD z = s1_dd_add(p, lo_term);
    double mag = s1_f64_exp_dd(z.hi, z.lo);
    return neg_out ? -mag : mag;
}
static inline double s1_sin_poly(double r, double r2) {
    double p = -7.6471637318198164055e-13 + r2 * 2.8114572543455205981e-15;
    p = 1.6059043836821613341e-10 + r2 * p;
    p = -2.5052108385441720224e-08 + r2 * p;
    p = 2.7557319223985892511e-06 + r2 * p;
    p = -0.00019841269841269841253 + r2 * p;
    p = 0.0083333333333333332177 + r2 * p;
    p = -0.16666666666666665741 + r2 * p;
    return r + (r * r2) * p;
}
static inline double s1_cos_poly(double r2) {
    double p = -1.1470745597729724507e-11 + r2 * 4.7794773323873852534e-14;
    p = 2.0876756987868100187e-09 + r2 * p;
    p = -2.7557319223985888276e-07 + r2 * p;
    p = 2.4801587301587301566e-05 + r2 * p;
    p = -0.0013888888888888889419 + r2 * p;
    p = 0.041666666666666664354 + r2 * p;
    p = -0.5 + r2 * p;
    return 1.0 + r2 * p;
}
/* 1280-bit binary expansion of 2/pi (big-endian 32-bit words after binary point) for exact Payne-Hanek. */
static const uint32_t g_s1_two_over_pi[40] = {
    0xA2F9836Eu, 0x4E441529u, 0xFC2757D1u, 0xF534DDC0u,
    0xDB629599u, 0x3C439041u, 0xFE5163ABu, 0xDEBBC561u,
    0xB7246E3Au, 0x424DD2E0u, 0x06492EEAu, 0x09D1921Cu,
    0xFE1DEB1Cu, 0xB129A73Eu, 0xE88235F5u, 0x2EBB4484u,
    0xE99C7026u, 0xB45F7E41u, 0x3991D639u, 0x835339F4u,
    0x9C845F8Bu, 0xBDF9283Bu, 0x1FF897FFu, 0xDE05980Fu,
    0xEF2F118Bu, 0x5A0A6D1Fu, 0x6D367ECFu, 0x27CB09B7u,
    0x4F463F66u, 0x9E5FEA2Du, 0x7527BAC7u, 0xEBE5F17Bu,
    0x3D0739F7u, 0x8A5292EAu, 0x6BFB5FB1u, 0x1F8D5D08u,
    0x56033046u, 0xFC7B6BABu, 0xF0CFBC20u, 0x9AF4361Du
};
static inline uint64_t s1_ph_get_u64(const uint32_t *prod, int b) {
    int w = b >> 5;
    unsigned o = (unsigned)(b & 31);
    if (o == 0u) return ((uint64_t)prod[w] << 32) | (uint64_t)prod[w + 1];
    uint32_t hi = (prod[w] << o) | (prod[w + 1] >> (32u - o));
    uint32_t lo = (prod[w + 1] << o) | (prod[w + 2] >> (32u - o));
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}
static S1_NOINLINE int64_t s1_trig_reduce_large(double x, double *out_r) {
    uint64_t u = s1_dbl_to_u64(x);
    int neg = (int)(u >> 63);
    int exp = (int)((u >> 52) & 0x7FFu) - 1023;
    uint64_t mant = (1ULL << 52) | (u & 0x000FFFFFFFFFFFFFULL);
    int e = exp - 52;
    int k0 = (e > 34) ? ((e - 2) / 32) : 0;
    uint64_t m0 = mant & 0xFFFFFFFFULL;
    uint64_t m1 = mant >> 32;
    uint64_t acc[9];
    memset(acc, 0, sizeof(acc));
    for (int i = 0; i < 7; ++i) {
        uint64_t wi = (uint64_t)g_s1_two_over_pi[k0 + i];
        uint64_t p0 = m0 * wi;
        uint64_t p1 = m1 * wi;
        acc[i + 2] += p0 & 0xFFFFFFFFULL;
        acc[i + 1] += (p0 >> 32) + (p1 & 0xFFFFFFFFULL);
        acc[i]     += (p1 >> 32);
    }
    uint32_t prod[9];
    uint64_t carry = 0ULL;
    for (int j = 8; j >= 0; --j) {
        uint64_t v = acc[j] + carry;
        prod[j] = (uint32_t)(v & 0xFFFFFFFFULL);
        carry = v >> 32;
    }
    int sh = e - 32 * k0;
    int b1 = sh + 62;
    int b0 = sh + 63;
    int bf = sh + 64;
    uint32_t q1 = (prod[b1 >> 5] >> (31u - (unsigned)(b1 & 31))) & 1u;
    uint32_t q0 = (prod[b0 >> 5] >> (31u - (unsigned)(b0 & 31))) & 1u;
    int64_t q = (int64_t)((q1 << 1) | q0);
    uint64_t f_hi = s1_ph_get_u64(prod, bf);
    uint64_t f_lo = s1_ph_get_u64(prod, bf + 64);
    int f_sign = 1;
    if ((f_hi >> 63) != 0ULL) {
        q = (q + 1) & 3;
        f_lo = ~f_lo + 1ULL;
        f_hi = ~f_hi + (f_lo == 0ULL ? 1ULL : 0ULL);
        f_sign = -1;
    }
    double r = 0.0;
    if (f_hi != 0ULL || f_lo != 0ULL) {
        int lz = 0;
        if (f_hi == 0ULL) {
            f_hi = f_lo;
            f_lo = 0ULL;
            lz = 64;
        }
        int c = __builtin_clzll(f_hi);
        if (c > 0) {
            f_hi = (f_hi << (unsigned)c) | (f_lo >> (unsigned)(64 - c));
            f_lo <<= (unsigned)c;
            lz += c;
        }
        if (lz <= 900) {
            uint64_t top53 = f_hi >> 11;
            uint64_t next53 = ((f_hi & 0x7FFULL) << 42) | (f_lo >> 22);
            double scale_hi = s1_u64_to_dbl((uint64_t)(1023 - 53 - lz) << 52);
            double scale_lo = s1_u64_to_dbl((uint64_t)(1023 - 106 - lz) << 52);
            double d_hi = (double)top53 * scale_hi;
            double d_lo = (double)next53 * scale_lo;
            const double PI2_HI = 0x1.921fb54442d18p+0;
            const double PI2_LO = 0x1.1a62633145c07p-54;
            r = (d_hi * PI2_HI) + (d_hi * PI2_LO + d_lo * PI2_HI);
            if (f_sign < 0) r = -r;
        }
    }
    if (neg) {
        q = (-q) & 3;
        r = -r;
    }
    *out_r = r;
    return q;
}
static inline int64_t s1_trig_reduce(double x, double *out_r) {
    if (__builtin_expect(s1_f64_fabs_bits(x) > 0x1p19, 0)) {
        return s1_trig_reduce_large(x, out_r);
    }
    const double INV_PI2 = 0.636619772367581343076;
    const double PI2_HI  = 0x1.921fb54400000p+0;
    const double PI2_LO  = 0x1.0b4611a600000p-34;
    const double PI2_LO2 = 0x1.3198a2e037073p-69;
    double kd = x * INV_PI2;
    int64_t k = (int64_t)(kd >= 0.0 ? (kd + 0.5) : (kd - 0.5));
    double dk = (double)k;
    *out_r = ((x - dk * PI2_HI) - dk * PI2_LO) - dk * PI2_LO2;
    return k & 3;
}
double s1_f64_sin(double x) {
    if (__builtin_expect(s1_f64_isnan(x) || s1_f64_isinf(x), 0)) return s1_f64_qnan();
    if (x == 0.0) return x;
    double r = 0.0;
    int64_t q = s1_trig_reduce(x, &r);
    double r2 = r * r;
    double res = (q & 1) ? s1_cos_poly(r2) : s1_sin_poly(r, r2);
    return (q & 2) ? -res : res;
}
double s1_f64_cos(double x) {
    if (__builtin_expect(s1_f64_isnan(x) || s1_f64_isinf(x), 0)) return s1_f64_qnan();
    double r = 0.0;
    int64_t q = (s1_trig_reduce(x, &r) + 1) & 3;
    double r2 = r * r;
    double res = (q & 1) ? s1_cos_poly(r2) : s1_sin_poly(r, r2);
    return (q & 2) ? -res : res;
}
double s1_f64_tan(double x) {
    if (x == 0.0) return x;
    return s1_f64_sin(x) / s1_f64_cos(x);
}
double s1_f64_sinh(double x) {
    if (s1_f64_isnan(x)) return s1_f64_qnan();
    if (x == 0.0) return x;
    int neg = s1_f64_signbit(x);
    double ax = s1_f64_fabs_bits(x);
    double res;
    if (ax < 0x1p-28) {
        res = ax;
    } else if (ax < 22.0) {
        double t = s1_f64_expm1(ax);
        res = 0.5 * (t + t / (t + 1.0));
    } else if (ax <= 0x1.62e42fefa39efp+9) {
        res = 0.5 * s1_f64_exp_dd(ax, 0.0);
    } else if (ax < 711.0) {
        double w = s1_f64_exp_dd(0.5 * ax, 0.0);
        res = (0.5 * w) * w;
    } else {
        res = s1_f64_pos_inf();
    }
    return neg ? -res : res;
}
double s1_f64_cosh(double x) {
    if (s1_f64_isnan(x)) return s1_f64_qnan();
    double ax = s1_f64_fabs_bits(x);
    if (ax < 0x1p-27) return 1.0;
    if (ax < 22.0) {
        double e = s1_f64_exp_dd(ax, 0.0);
        return 0.5 * (e + 1.0 / e);
    }
    if (ax <= 0x1.62e42fefa39efp+9) return 0.5 * s1_f64_exp_dd(ax, 0.0);
    if (ax < 711.0) {
        double w = s1_f64_exp_dd(0.5 * ax, 0.0);
        return (0.5 * w) * w;
    }
    return s1_f64_pos_inf();
}
double s1_f64_tanh(double x) {
    if (s1_f64_isnan(x)) return s1_f64_qnan();
    if (x == 0.0) return x;
    int neg = s1_f64_signbit(x);
    double ax = s1_f64_fabs_bits(x);
    double res;
    if (ax < 0x1p-28) {
        res = ax;
    } else if (ax < 22.0) {
        double t = s1_f64_expm1(2.0 * ax);
        res = t / (t + 2.0);
    } else {
        res = 1.0;
    }
    return neg ? -res : res;
}
static double s1_f64_sqrt_impl(double x);
static double s1_atan_unit(double z) {
    double v = z / (1.0 + s1_f64_sqrt_impl(1.0 + z * z));
    double v2 = v * v, term = v, sum = v;
    for (int i = 1; i <= 20; ++i) { term *= -v2; sum += term / (double)(2 * i + 1); }
    return 2.0 * sum;
}
double s1_f64_atan2(double y, double x) {
    const double PI           = 3.1415926535897932384626433832795;
    const double HALF_PI      = 1.5707963267948966192313216916398;
    const double QTR_PI       = 0.7853981633974483096156608458199;
    const double THREE_QTR_PI = 2.3561944901923449288469825374596;
    if (s1_f64_isnan(y) || s1_f64_isnan(x)) return s1_f64_qnan();
    int yneg = s1_f64_signbit(y);
    int xneg = s1_f64_signbit(x);
    if (y == 0.0) {
        if (xneg) return yneg ? -PI : PI;
        return yneg ? -0.0 : 0.0;
    }
    if (x == 0.0) return yneg ? -HALF_PI : HALF_PI;
    int yinf = s1_f64_isinf(y);
    int xinf = s1_f64_isinf(x);
    if (yinf) {
        if (xinf) {
            double mag = xneg ? THREE_QTR_PI : QTR_PI;
            return yneg ? -mag : mag;
        }
        return yneg ? -HALF_PI : HALF_PI;
    }
    if (xinf) {
        if (xneg) return yneg ? -PI : PI;
        return yneg ? -0.0 : 0.0;
    }
    double ay = s1_f64_fabs_bits(y);
    double ax = s1_f64_fabs_bits(x);
    double a = (ay <= ax) ? s1_atan_unit(ay / ax) : (HALF_PI - s1_atan_unit(ax / ay));
    if (xneg) a = PI - a;
    return yneg ? -a : a;
}

double s1_f64_abs(double x) {
    if (s1_f64_isnan(x)) return s1_f64_qnan();
    return s1_f64_fabs_bits(x);
}
double s1_f64_min(double a, double b) {
    if (s1_f64_isnan(a) || s1_f64_isnan(b)) return s1_f64_qnan();
    if (a < b) return a;
    if (b < a) return b;
    return s1_f64_signbit(a) ? a : b;
}
double s1_f64_max(double a, double b) {
    if (s1_f64_isnan(a) || s1_f64_isnan(b)) return s1_f64_qnan();
    if (a > b) return a;
    if (b > a) return b;
    return s1_f64_signbit(a) ? b : a;
}

S1Word s1_char32_checked(int64_t cp, int64_t invalid_tag) {
    S1Word out;
    if (cp >= 0 && cp <= 0x10FFFF && !(cp >= 0xD800 && cp <= 0xDFFF)) {
        out.tag = 0; out.val = cp;
    } else {
        out.tag = invalid_tag; out.val = 0;
    }
    return out;
}

int64_t s1_str_codepoints(int64_t str_ptr) {
    int64_t out = s1_arr_empty();
    if (str_ptr == 0) return out;
    const S1Str *s = (const S1Str *)(uintptr_t)str_ptr;
    const uint8_t *p = (const uint8_t *)s->bytes;
    int64_t n = s->len, i = 0;
    while (i < n) {
        uint8_t b0 = p[i];
        int64_t cp = b0;
        int64_t step = 1;
        if ((b0 & 0x80u) == 0) {
            cp = b0; step = 1;
        } else if ((b0 & 0xE0u) == 0xC0u && i + 1 < n) {
            cp = ((int64_t)(b0 & 0x1Fu) << 6) | (int64_t)(p[i + 1] & 0x3Fu); step = 2;
        } else if ((b0 & 0xF0u) == 0xE0u && i + 2 < n) {
            cp = ((int64_t)(b0 & 0x0Fu) << 12) | ((int64_t)(p[i + 1] & 0x3Fu) << 6) | (int64_t)(p[i + 2] & 0x3Fu); step = 3;
        } else if ((b0 & 0xF8u) == 0xF0u && i + 3 < n) {
            cp = ((int64_t)(b0 & 0x07u) << 18) | ((int64_t)(p[i + 1] & 0x3Fu) << 12) | ((int64_t)(p[i + 2] & 0x3Fu) << 6) | (int64_t)(p[i + 3] & 0x3Fu); step = 4;
        }
        out = s1_arr_push_rc(out, cp, 0);
        i += step;
    }
    return out;
}

int64_t s1_rat_add(int64_t ap, int64_t bp);
int64_t s1_rat_sub(int64_t ap, int64_t bp);
int64_t s1_rat_mul(int64_t ap, int64_t bp);
int64_t s1_rat_div(int64_t ap, int64_t bp);

static int64_t s1_op_trampoline(int64_t op_code, int64_t a, int64_t b) {
    switch (op_code) {
        case S1_OP_INT_ADD: {
            int64_t r = s1_int_add_slow(a, b);
            if (g_s1_bigint_active != 0) { s1_int_drop(a); s1_int_drop(b); }
            return r;
        }
        case S1_OP_INT_SUB: {
            int64_t r = s1_int_sub_slow(a, b);
            if (g_s1_bigint_active != 0) { s1_int_drop(a); s1_int_drop(b); }
            return r;
        }
        case S1_OP_INT_MUL: {
            int64_t r = s1_int_mul_slow(a, b);
            if (g_s1_bigint_active != 0) { s1_int_drop(a); s1_int_drop(b); }
            return r;
        }
        case S1_OP_INT_DIV: {
            int64_t r = s1_int_div_slow(a, b);
            if (g_s1_bigint_active != 0) { s1_int_drop(a); s1_int_drop(b); }
            return r;
        }
        case S1_OP_INT_MIN: {
            int c = s1_scalar_cmp(a, b);
            int64_t r = c <= 0 ? a : b;
            int64_t loser = c <= 0 ? b : a;
            if (g_s1_bigint_active != 0) s1_int_drop(loser);
            return r;
        }
        case S1_OP_INT_MAX: {
            int c = s1_scalar_cmp(a, b);
            int64_t r = c >= 0 ? a : b;
            int64_t loser = c >= 0 ? b : a;
            if (g_s1_bigint_active != 0) s1_int_drop(loser);
            return r;
        }
        case S1_OP_BOOL_AND: return (a != 0 && b != 0) ? 1 : 0;
        case S1_OP_BOOL_OR: return (a != 0 || b != 0) ? 1 : 0;
        case S1_OP_INT_BITAND: {
            int64_t r = s1_int_bitand(a, b);
            if (g_s1_bigint_active != 0) { s1_int_drop(a); s1_int_drop(b); }
            return r;
        }
        case S1_OP_INT_BITOR: {
            int64_t r = s1_int_bitor(a, b);
            if (g_s1_bigint_active != 0) { s1_int_drop(a); s1_int_drop(b); }
            return r;
        }
        case S1_OP_INT_BITXOR: {
            int64_t r = s1_int_bitxor(a, b);
            if (g_s1_bigint_active != 0) { s1_int_drop(a); s1_int_drop(b); }
            return r;
        }
        case S1_OP_F64_ADD: { double da, db; memcpy(&da, &a, 8); memcpy(&db, &b, 8); return s1_canon_f64_bits(da + db); }
        case S1_OP_F64_SUB: { double da, db; memcpy(&da, &a, 8); memcpy(&db, &b, 8); return s1_canon_f64_bits(da - db); }
        case S1_OP_F64_MUL: { double da, db; memcpy(&da, &a, 8); memcpy(&db, &b, 8); return s1_canon_f64_bits(da * db); }
        case S1_OP_F64_DIV: { double da, db; memcpy(&da, &a, 8); memcpy(&db, &b, 8); return s1_canon_f64_bits(da / db); }
        case S1_OP_RAT_ADD: { int64_t r = s1_rat_add(a, b); s1_rc_drop(a); s1_rc_drop(b); return r; }
        case S1_OP_RAT_SUB: { int64_t r = s1_rat_sub(a, b); s1_rc_drop(a); s1_rc_drop(b); return r; }
        case S1_OP_RAT_MUL: { int64_t r = s1_rat_mul(a, b); s1_rc_drop(a); s1_rc_drop(b); return r; }
        case S1_OP_RAT_DIV: { int64_t r = s1_rat_div(a, b); s1_rc_drop(a); s1_rc_drop(b); return r; }
        case S1_OP_F64_MIN: { double da, db; memcpy(&da, &a, 8); memcpy(&db, &b, 8); return s1_canon_f64_bits(s1_f64_min(da, db)); }
        case S1_OP_F64_MAX: { double da, db; memcpy(&da, &a, 8); memcpy(&db, &b, 8); return s1_canon_f64_bits(s1_f64_max(da, db)); }
        case S1_OP_RAT_MIN: {
            int64_t c = s1_rat_cmp(a, b);
            int64_t r = c <= 0 ? a : b;
            s1_rc_drop(c <= 0 ? b : a);
            return r;
        }
        case S1_OP_RAT_MAX: {
            int64_t c = s1_rat_cmp(a, b);
            int64_t r = c >= 0 ? a : b;
            s1_rc_drop(c >= 0 ? b : a);
            return r;
        }
        default:
            fprintf(stderr, "zed-s1-rt: unknown op_code %lld in s1_op_trampoline\n", (long long)op_code);
            fflush(stdout);
            fflush(stderr);
            abort();
    }
}

int64_t s1_op_closure(int64_t op_code) {
    return s1_box_pair_rc((int64_t)(uintptr_t)&s1_op_trampoline, op_code, S1_PAIR_NONE);
}

int64_t s1_arr_scan1(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 0) return s1_arr_empty();
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t acc = s1_arr_at(a, 0);
    s1_dup_elem(acc, erc);
    s1_dup_elem(acc, erc);
    int64_t out = s1_arr_push_rc(s1_arr_empty(), acc, (int64_t)erc);
    for (int64_t i = 1; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        acc = fn(env, acc, el);
        s1_dup_elem(acc, erc);
        out = s1_arr_push_rc(out, acc, (int64_t)erc);
    }
    s1_drop_elem(acc, erc);
    return out;
}

S1Word s1_arr_reduce(int64_t arr_ptr, int64_t clo_ptr, int64_t none_tag) {
    S1Word out;
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 0) { out.tag = none_tag; out.val = 0; return out; }
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t acc = s1_arr_at(a, 0);
    s1_dup_elem(acc, erc);
    for (int64_t i = 1; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        acc = fn(env, acc, el);
    }
    out.tag = 0; out.val = acc;
    return out;
}

static int s1_box_cmp_fmask_rc(int64_t a, int64_t b, uint64_t fmask, int a_rc, int b_rc) {
    if (a_rc == 0 && b_rc == 0) {
        return (fmask & 2ULL) ? s1_f64_bits_cmp(a, b) : s1_scalar_cmp(a, b);
    }
    if (a_rc != b_rc && a_rc >= 0 && b_rc >= 0) return a_rc ? 1 : -1;
    if (a == b) return 0;
    if (a == 0 || b == 0) return a < b ? -1 : 1;
    if ((a_rc < 0 && !s1_is_live_rt_obj(a)) || (b_rc < 0 && !s1_is_live_rt_obj(b))) {
        return s1_val_cmp_rc(a, b, a_rc, b_rc);
    }
    const S1RcHdr *ha = s1_chdr((const void *)(uintptr_t)a);
    const S1RcHdr *hb = s1_chdr((const void *)(uintptr_t)b);
    uint32_t ka = s1_hdr_kind(ha), kb = s1_hdr_kind(hb);
    if (ka != kb) return ka < kb ? -1 : 1;
    if (ka == S1_KIND_BOX) {
        uint32_t na = s1_hdr_aux(ha), nb = s1_hdr_aux(hb);
        if (na != nb) return na < nb ? -1 : 1;
        uint64_t rca = s1_hdr_hi48(ha), rcb = s1_hdr_hi48(hb);
        const int64_t *pa = (const int64_t *)(uintptr_t)a;
        const int64_t *pb = (const int64_t *)(uintptr_t)b;
        for (uint32_t i = 0u; i < na; ++i) {
            int c;
            if (i < 48u && (((fmask >> i) & 1ULL) != 0ULL)) {
                c = s1_f64_bits_cmp(pa[i], pb[i]);
            } else {
                int ra = (pa[i] != 0) && i < 48u && (((rca >> i) & 1ULL) != 0ULL);
                int rb = (pb[i] != 0) && i < 48u && (((rcb >> i) & 1ULL) != 0ULL);
                if (ra != rb) return ra ? 1 : -1;
                c = ra ? s1_val_cmp_rc(pa[i], pb[i], 1, 1) : s1_scalar_cmp(pa[i], pb[i]);
            }
            if (c != 0) return c;
        }
        return 0;
    }
    if (ka == S1_KIND_PAIR) {
        const int64_t *pa = (const int64_t *)(uintptr_t)a;
        const int64_t *pb = (const int64_t *)(uintptr_t)b;
        uint32_t aux_a = s1_hdr_aux(ha), aux_b = s1_hdr_aux(hb);
        int w0_rc_a = (pa[0] != 0) && (aux_a == S1_PAIR_W0_RC || aux_a == S1_PAIR_BOTH_RC);
        int w0_rc_b = (pb[0] != 0) && (aux_b == S1_PAIR_W0_RC || aux_b == S1_PAIR_BOTH_RC);
        int w1_rc_a = (pa[1] != 0) && s1_pair_w1_is_rc(ha, pa);
        int w1_rc_b = (pb[1] != 0) && s1_pair_w1_is_rc(hb, pb);
        int c0;
        if ((fmask & 1ULL) != 0ULL) c0 = s1_f64_bits_cmp(pa[0], pb[0]);
        else if (w0_rc_a != w0_rc_b) return w0_rc_a ? 1 : -1;
        else c0 = w0_rc_a ? s1_val_cmp_rc(pa[0], pb[0], 1, 1) : s1_scalar_cmp(pa[0], pb[0]);
        if (c0 != 0) return c0;
        if ((fmask & 2ULL) != 0ULL) return s1_f64_bits_cmp(pa[1], pb[1]);
        if (w1_rc_a != w1_rc_b) return w1_rc_a ? 1 : -1;
        return w1_rc_a ? s1_val_cmp_rc(pa[1], pb[1], 1, 1) : s1_scalar_cmp(pa[1], pb[1]);
    }
    return s1_val_cmp_rc(a, b, a_rc, b_rc);
}

static inline int s1_sort_key_cmp(
    int64_t a, int64_t b, int64_t sort_kind, uint64_t fmask, const int64_t *desc, uint32_t auto_rc
) {
    if (desc != NULL) return s1_val_cmp_desc_id_rc(a, b, desc, 2, (int)auto_rc, (int)auto_rc);
    if (sort_kind == S1_SORT_KIND_STR) {
        const S1Str *sa = s1_as_str(a), *sb = s1_as_str(b);
        return sa == sb ? 0 : s1_str_cmp_fast_nonnull(sa, sb);
    }
    if (sort_kind == S1_SORT_KIND_F64) return s1_f64_bits_cmp(a, b);
    if (sort_kind == S1_SORT_KIND_RAT) return (int)s1_rat_cmp(a, b);
    if (sort_kind == S1_SORT_KIND_VAL) {
        if (!auto_rc) return s1_scalar_cmp(a, b);
        return fmask != 0ULL ? s1_box_cmp_fmask_rc(a, b, fmask, 1, 1) : s1_val_cmp_rc(a, b, 1, 1);
    }
    return auto_rc ? s1_val_cmp_rc(a, b, 1, 1) : s1_scalar_cmp(a, b);
}

static void s1_merge_sort_words(
    int64_t *arr, int64_t n, int64_t sort_kind, uint64_t fmask,
    const int64_t *desc, uint32_t auto_rc, int64_t dir_desc
) {
    if (n <= 1) return;
    if ((uint64_t)n > SIZE_MAX / sizeof(int64_t)) s1_oom_abort("s1_merge_sort_vals");
    int64_t *buf = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (!buf) s1_oom_abort("s1_merge_sort_vals");
    int64_t *src = arr, *dst = buf;
    for (int64_t width = 1; width < n; width <<= 1) {
        for (int64_t lo = 0; lo < n; lo += width << 1) {
            int64_t rem = n - lo;
            int64_t mid = rem > width ? lo + width : n;
            int64_t hi = rem > (width << 1) ? lo + (width << 1) : n;
            int64_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) {
                int c = s1_sort_key_cmp(src[i], src[j], sort_kind, fmask, desc, auto_rc);
                if (dir_desc != 0) c = -c;
                if (c <= 0) dst[k++] = src[i++];
                else dst[k++] = src[j++];
            }
            while (i < mid) dst[k++] = src[i++];
            while (j < hi) dst[k++] = src[j++];
        }
        int64_t *sw = src; src = dst; dst = sw;
    }
    if (src != arr) memcpy(arr, src, (size_t)n * sizeof(int64_t));
    free(buf);
}

int64_t s1_arr_sort_dir(int64_t arr_ptr, int64_t key_spec, int64_t desc) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 1) {
        int64_t r = arr_ptr != 0 ? arr_ptr : s1_arr_empty();
        s1_rc_dup(r);
        return r;
    }
    uint32_t erc = s1_arr_elem_rc(a);
    const int64_t *eq_desc = NULL;
    int64_t sort_kind;
    uint64_t fmask = 0ULL;
    if (key_spec > 15LL && (key_spec & 7LL) == S1_SORT_KIND_DESC) {
        eq_desc = (const int64_t *)(uintptr_t)(key_spec & ~7LL);
        sort_kind = S1_SORT_KIND_VAL;
    } else {
        sort_kind = key_spec < 0 ? S1_SORT_KIND_VAL : (key_spec & 15LL);
        fmask = key_spec < 0 ? 0ULL : ((uint64_t)key_spec >> 4);
    }
    if (erc != 0u && eq_desc == NULL && fmask == 0ULL) {
        if (sort_kind == S1_SORT_KIND_F64) {
            sort_kind = S1_SORT_KIND_VAL;
        } else if (sort_kind == S1_SORT_KIND_RAT) {
            int64_t e0 = s1_arr_at(a, 0);
            if (e0 != 0 && s1_is_heap_ptr(e0)) {
                const S1RcHdr *h0 = s1_chdr((const void *)(uintptr_t)e0);
                if (s1_hdr_kind(h0) != S1_KIND_STR || s1_hdr_aux(h0) != S1_AUX_RAT) {
                    sort_kind = S1_SORT_KIND_VAL;
                }
            }
        }
    }
    if ((uint64_t)a->len > SIZE_MAX / sizeof(int64_t)) s1_oom_abort("s1_arr_sort_dir_rc");
    int64_t *tmp = (int64_t *)malloc((size_t)a->len * sizeof(int64_t));
    if (!tmp) s1_oom_abort("s1_arr_sort_dir_rc");
    for (int64_t i = 0; i < a->len; ++i) tmp[i] = s1_arr_at(a, i);
    s1_merge_sort_words(tmp, a->len, sort_kind, fmask, eq_desc, erc, desc);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        if (erc != 0u || sort_kind != S1_SORT_KIND_F64) s1_dup_elem(tmp[i], erc);
        out = s1_arr_push_rc(out, tmp[i], (int64_t)erc);
    }
    free(tmp);
    return out;
}

int64_t s1_arr_sort(int64_t arr_ptr, int64_t key_kind) {
    return s1_arr_sort_dir(arr_ptr, key_kind, 0);
}

int64_t s1_arr_reverse(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 1) {
        int64_t r = arr_ptr != 0 ? arr_ptr : s1_arr_empty();
        s1_rc_dup(r);
        return r;
    }
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = a->len - 1; i >= 0; --i) {
        int64_t v = s1_arr_at(a, i);
        s1_dup_elem(v, erc);
        out = s1_arr_push_rc(out, v, (int64_t)erc);
    }
    return out;
}

int64_t s1_arr_group(int64_t arr_ptr, int64_t clo_ptr, int64_t key_kind) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t kv_rc = (key_kind != 0 ? 1 : 0) | 2; /* val is always an inner S1MapNode (RC) */
    int64_t bucket_kv_rc = erc ? 2 : 0;          /* inner key is int (0), val RC iff erc */
    int64_t m = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        int64_t k = fn(env, el);
        if (i == 0 && key_kind == 0 && s1_is_live_rt_obj(k)) {
            const S1RcHdr *kh = s1_chdr((const void *)(uintptr_t)k);
            kv_rc = 1 | 2;
            key_kind = (s1_hdr_kind(kh) == S1_KIND_STR && s1_hdr_aux(kh) == 0u) ? 1 : -1;
        }
        S1Word cur = s1_map_get(m, k, key_kind, -1);
        int64_t bucket = (cur.tag == 0) ? cur.val : 0;
        s1_dup_elem(el, erc);
        bucket = s1_map_set_rc(bucket, i, el, 0, bucket_kv_rc);
        m = s1_map_set_rc(m, k, bucket, key_kind, kv_rc);
    }
    return m;
}

static S1MapNode *s1_map_map_rec(const S1MapNode *n, S1Clo1 fn, int64_t env, int env_rc, uint32_t in_flags, uint32_t out_flags) {
    if (!n) return NULL;
    int64_t k = n->key;
    s1_dup_elem(k, in_flags & 1u);
    int64_t v = n->val;
    if (env_rc) s1_rc_dup(env);
    s1_dup_elem(v, (in_flags >> 1) & 1u);
    int64_t nv = fn(env, v);
    S1MapNode *nl = s1_map_map_rec(n->left, fn, env, env_rc, in_flags, out_flags);
    S1MapNode *nr = s1_map_map_rec(n->right, fn, env, env_rc, in_flags, out_flags);
    return s1_m_make(k, nv, nl, nr, out_flags);
}

int64_t s1_map_map_vals_rc(int64_t map_ptr, int64_t clo_ptr, int64_t out_val_rc) {
    if (map_ptr == 0) return 0;
    const S1MapNode *m = (const S1MapNode *)(uintptr_t)map_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t in_f = s1_m_flags(m);
    uint64_t hi = s1_hdr_hi48(s1_chdr(m));
    uint32_t out_f = (in_f & 1u) | (out_val_rc != 0 ? 2u : 0u);
    S1MapNode *res = s1_map_map_rec(m, fn, env, env_rc, in_f, out_f);
    if (res != NULL && (out_f & 1u) != 0u && hi != 0u) {
        S1RcHdr *rh = s1_hdr(res);
        if (rh->rc != S1_RC_IMMORTAL) {
            rh->meta = s1_meta_pack(S1_KIND_MAP_NODE, s1_hdr_aux(rh), hi);
        }
    }
    return (int64_t)(uintptr_t)res;
}

int64_t s1_map_map_vals(int64_t map_ptr, int64_t clo_ptr) {
    if (map_ptr == 0) return 0;
    const S1MapNode *m = (const S1MapNode *)(uintptr_t)map_ptr;
    return s1_map_map_vals_rc(map_ptr, clo_ptr, (int64_t)((s1_m_flags(m) >> 1) & 1u));
}

/* --- Stack-only exact unsigned big-integer helpers for locale-independent f64 parse/format (C21/C23) --- */
#define S1_UBIG_MAX_LIMBS 160u
typedef struct S1Ubig {
    uint32_t len;
    uint32_t d[S1_UBIG_MAX_LIMBS];
} S1Ubig;

static inline void s1_ubig_norm(S1Ubig *a) {
    while (a->len > 0u && a->d[a->len - 1u] == 0u) a->len -= 1u;
}

static inline void s1_ubig_set_u64(S1Ubig *a, uint64_t v) {
    if (v == 0ULL) { a->len = 0u; return; }
    a->d[0] = (uint32_t)v;
    if ((v >> 32) != 0ULL) {
        a->d[1] = (uint32_t)(v >> 32);
        a->len = 2u;
    } else {
        a->len = 1u;
    }
}

static int s1_ubig_cmp(const S1Ubig *a, const S1Ubig *b) {
    if (a->len != b->len) return a->len < b->len ? -1 : 1;
    for (uint32_t i = a->len; i > 0u; --i) {
        uint32_t av = a->d[i - 1u], bv = b->d[i - 1u];
        if (av != bv) return av < bv ? -1 : 1;
    }
    return 0;
}

static int s1_ubig_bitlen(const S1Ubig *a) {
    if (a->len == 0u) return 0;
    return (int)(a->len - 1u) * 32 + (32 - __builtin_clz(a->d[a->len - 1u]));
}

static void s1_ubig_add_inplace(S1Ubig *a, const S1Ubig *b) {
    uint32_t n = a->len > b->len ? a->len : b->len;
    uint64_t carry = 0ULL;
    for (uint32_t i = 0u; i < n; ++i) {
        uint64_t av = i < a->len ? (uint64_t)a->d[i] : 0ULL;
        uint64_t bv = i < b->len ? (uint64_t)b->d[i] : 0ULL;
        uint64_t s = av + bv + carry;
        a->d[i] = (uint32_t)s;
        carry = s >> 32;
    }
    a->len = n;
    if (carry != 0ULL && a->len < S1_UBIG_MAX_LIMBS) {
        a->d[a->len++] = (uint32_t)carry;
    }
    s1_ubig_norm(a);
}

static void s1_ubig_sub_inplace(S1Ubig *a, const S1Ubig *b) {
    uint64_t borrow = 0ULL;
    for (uint32_t i = 0u; i < a->len; ++i) {
        uint64_t av = (uint64_t)a->d[i];
        uint64_t bv = (i < b->len ? (uint64_t)b->d[i] : 0ULL) + borrow;
        if (av >= bv) {
            a->d[i] = (uint32_t)(av - bv);
            borrow = 0ULL;
        } else {
            a->d[i] = (uint32_t)((1ULL << 32) + av - bv);
            borrow = 1ULL;
        }
    }
    s1_ubig_norm(a);
}

static void s1_ubig_mul_u32_add(S1Ubig *a, uint32_t mul, uint32_t add) {
    uint64_t carry = (uint64_t)add;
    for (uint32_t i = 0u; i < a->len; ++i) {
        uint64_t cur = (uint64_t)a->d[i] * (uint64_t)mul + carry;
        a->d[i] = (uint32_t)cur;
        carry = cur >> 32;
    }
    if (carry != 0ULL && a->len < S1_UBIG_MAX_LIMBS) {
        a->d[a->len++] = (uint32_t)carry;
    }
    s1_ubig_norm(a);
}

static void s1_ubig_mul_pow10(S1Ubig *a, uint32_t p) {
    static const uint32_t p10[9] = {
        1u, 10u, 100u, 1000u, 10000u, 100000u, 1000000u, 10000000u, 100000000u
    };
    if (a->len == 0u || p == 0u) return;
    while (p >= 9u) {
        s1_ubig_mul_u32_add(a, 1000000000u, 0u);
        p -= 9u;
    }
    if (p > 0u) s1_ubig_mul_u32_add(a, p10[p], 0u);
}

static void s1_ubig_shl_inplace(S1Ubig *a, uint32_t shift) {
    if (a->len == 0u || shift == 0u) return;
    uint32_t ws = shift >> 5;
    uint32_t bs = shift & 31u;
    uint32_t old_len = a->len;
    if (bs == 0u) {
        uint32_t nlen = old_len + ws;
        if (nlen > S1_UBIG_MAX_LIMBS) nlen = S1_UBIG_MAX_LIMBS;
        for (uint32_t i = nlen; i > ws; --i) a->d[i - 1u] = a->d[i - 1u - ws];
        for (uint32_t i = 0u; i < ws && i < S1_UBIG_MAX_LIMBS; ++i) a->d[i] = 0u;
        a->len = nlen;
    } else {
        uint32_t top = a->d[old_len - 1u] >> (32u - bs);
        uint32_t nlen = old_len + ws + (top != 0u ? 1u : 0u);
        if (nlen > S1_UBIG_MAX_LIMBS) nlen = S1_UBIG_MAX_LIMBS;
        if (top != 0u && old_len + ws < S1_UBIG_MAX_LIMBS) a->d[old_len + ws] = top;
        for (uint32_t i = old_len; i > 0u; --i) {
            uint32_t idx = i - 1u;
            uint32_t lo = a->d[idx] << bs;
            uint32_t hi = (idx > 0u) ? (a->d[idx - 1u] >> (32u - bs)) : 0u;
            if (idx + ws < S1_UBIG_MAX_LIMBS) a->d[idx + ws] = lo | hi;
        }
        for (uint32_t i = 0u; i < ws && i < S1_UBIG_MAX_LIMBS; ++i) a->d[i] = 0u;
        a->len = nlen;
    }
    s1_ubig_norm(a);
}

static void s1_ubig_shr1_inplace(S1Ubig *a) {
    uint32_t carry = 0u;
    for (uint32_t i = a->len; i > 0u; --i) {
        uint32_t v = a->d[i - 1u];
        a->d[i - 1u] = (v >> 1) | carry;
        carry = (v & 1u) << 31;
    }
    s1_ubig_norm(a);
}

/* Exact locale-independent strict finite decimal IEEE-754 f64 parser (mirrors zed/selfhost/num/convert_cast.zed).
 * Returns 1 and writes canonical IEEE-754 bits to `*out_bits` on valid finite decimal/scientific text, else 0. */
static int s1_parse_f64_dec_bytes(const uint8_t *p, size_t n, uint64_t *out_bits) {
    if (n == 0u) return 0;
    size_t i = 0u;
    int neg = 0;
    if (p[i] == '-') { neg = 1; i += 1u; }
    else if (p[i] == '+') { i += 1u; }
    uint8_t digs[772];
    size_t ndigs = 0u;
    int64_t exp_shift = 0;
    int sticky = 0;
    int saw_digit = 0;
    while (i < n && p[i] >= '0' && p[i] <= '9') {
        uint8_t c = p[i++];
        saw_digit = 1;
        if (ndigs == 0u && c == '0') continue;
        if (ndigs < 770u) {
            digs[ndigs++] = (uint8_t)(c - '0');
        } else {
            if (exp_shift < 1000000000LL) exp_shift += 1;
            if (c != '0') sticky = 1;
        }
    }
    if (i < n && p[i] == '.') {
        i += 1u;
        while (i < n && p[i] >= '0' && p[i] <= '9') {
            uint8_t c = p[i++];
            saw_digit = 1;
            if (ndigs == 0u && c == '0') {
                if (exp_shift > -1000000000LL) exp_shift -= 1;
                continue;
            }
            if (ndigs < 770u) {
                digs[ndigs++] = (uint8_t)(c - '0');
                if (exp_shift > -1000000000LL) exp_shift -= 1;
            } else {
                if (c != '0') sticky = 1;
            }
        }
    }
    if (!saw_digit) return 0;
    int64_t exp10 = 0;
    if (i < n && (p[i] == 'e' || p[i] == 'E')) {
        i += 1u;
        int exp_neg = 0;
        if (i < n && p[i] == '-') { exp_neg = 1; i += 1u; }
        else if (i < n && p[i] == '+') { i += 1u; }
        size_t exp_start = i;
        int64_t mag = 0;
        while (i < n && p[i] >= '0' && p[i] <= '9') {
            int64_t d = (int64_t)(p[i++] - '0');
            if (mag < 1000000000LL) {
                mag = mag * 10LL + d;
                if (mag > 1000000000LL) mag = 1000000000LL;
            }
        }
        if (i == exp_start) return 0;
        exp10 = exp_neg ? -mag : mag;
    }
    if (i != n) return 0;
    uint64_t sign_bit = neg ? (1ULL << 63) : 0ULL;
    if (ndigs == 0u) {
        *out_bits = sign_bit;
        return 1;
    }
    if (sticky) {
        digs[ndigs++] = 1u;
        exp_shift -= 1;
    }
    int64_t net_exp = exp10 + exp_shift;
    int64_t sci_exp = net_exp + (int64_t)ndigs - 1LL;
    if (sci_exp > 309LL) return 0;
    if (sci_exp < -325LL) {
        *out_bits = sign_bit;
        return 1;
    }
    while (ndigs > 1u && digs[ndigs - 1u] == 0u) {
        ndigs -= 1u;
        net_exp += 1;
    }
    /* Fast exact IEEE-754 single-rounding path: <= 15 sig digits and |net_exp| <= 22. */
    if (ndigs <= 15u && net_exp >= -22LL && net_exp <= 22LL) {
        static const double p10_exact[23] = {
            1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11,
            1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22
        };
        uint64_t m = 0ULL;
        for (size_t k = 0u; k < ndigs; ++k) m = m * 10ULL + (uint64_t)digs[k];
        double d = (double)m;
        if (net_exp > 0) d *= p10_exact[net_exp];
        else if (net_exp < 0) d /= p10_exact[-net_exp];
        uint64_t u = 0ULL;
        memcpy(&u, &d, sizeof(u));
        *out_bits = sign_bit | u;
        return 1;
    }
    /* Exact pure-stack arbitrary-precision decimal ratio -> IEEE-754 single RNE conversion. */
    S1Ubig num, den;
    s1_ubig_set_u64(&num, 0ULL);
    s1_ubig_set_u64(&den, 1ULL);
    size_t pos = 0u;
    static const uint32_t p10_u32[10] = {
        1u, 10u, 100u, 1000u, 10000u, 100000u, 1000000u, 10000000u, 100000000u, 1000000000u
    };
    while (pos < ndigs) {
        size_t chunk = ndigs - pos;
        if (chunk > 9u) chunk = 9u;
        uint32_t v = 0u;
        for (size_t k = 0u; k < chunk; ++k) v = v * 10u + (uint32_t)digs[pos + k];
        s1_ubig_mul_u32_add(&num, p10_u32[chunk], v);
        pos += chunk;
    }
    if (net_exp > 0) s1_ubig_mul_pow10(&num, (uint32_t)net_exp);
    else if (net_exp < 0) s1_ubig_mul_pow10(&den, (uint32_t)(-net_exp));
    int bn = s1_ubig_bitlen(&num) - 1;
    int bd = s1_ubig_bitlen(&den) - 1;
    int e = bn - bd;
    {
        S1Ubig cl = num, cr = den;
        if (e < 0) s1_ubig_shl_inplace(&cl, (uint32_t)(-e));
        else if (e > 0) s1_ubig_shl_inplace(&cr, (uint32_t)e);
        if (s1_ubig_cmp(&cl, &cr) < 0) e -= 1;
    }
    if (e > 1023) return 0;
    if (e < -1075) {
        *out_bits = sign_bit;
        return 1;
    }
    int eff_mant = (e < -1022) ? (52 - (-1022 - e)) : 52;
    int shift = eff_mant - e;
    if (shift > 0) s1_ubig_shl_inplace(&num, (uint32_t)shift);
    else if (shift < 0) s1_ubig_shl_inplace(&den, (uint32_t)(-shift));
    uint64_t q = 0ULL;
    if (eff_mant >= 0) {
        S1Ubig dsh = den;
        s1_ubig_shl_inplace(&dsh, (uint32_t)eff_mant);
        for (int bit = eff_mant; bit >= 0; --bit) {
            if (s1_ubig_cmp(&num, &dsh) >= 0) {
                s1_ubig_sub_inplace(&num, &dsh);
                q |= (1ULL << (unsigned)bit);
            }
            if (bit > 0) s1_ubig_shr1_inplace(&dsh);
        }
    }
    /* Round half to even using exact remainder `num` vs `den / 2`. */
    s1_ubig_shl_inplace(&num, 1u);
    int rc = s1_ubig_cmp(&num, &den);
    if (rc > 0 || (rc == 0 && (q & 1ULL) != 0ULL)) q += 1ULL;
    if (q == 0ULL) {
        *out_bits = sign_bit;
        return 1;
    }
    if (e < -1022) {
        *out_bits = sign_bit | q;
        return 1;
    }
    if (q == (1ULL << 53)) {
        q >>= 1;
        e += 1;
    }
    if (e > 1023) return 0;
    uint64_t ff = q & 0x000FFFFFFFFFFFFFULL;
    *out_bits = sign_bit | ((uint64_t)(e + 1023) << 52) | ff;
    return 1;
}

S1Word s1_str_to_int(int64_t str_ptr, int64_t invalid_tag) {
    S1Word out;
    const S1Str *s = s1_as_str(str_ptr);
    if (s->len <= 0) {
        out.tag = invalid_tag; out.val = 0; return out;
    }
    const uint8_t *p = s->bytes;
    const uint8_t *end = p + (size_t)s->len;
    int neg = 0;
    if (*p == '-' || *p == '+') {
        neg = (*p == '-');
        ++p;
    }
    if (p >= end) {
        out.tag = invalid_tag; out.val = 0; return out;
    }
    for (const uint8_t *q = p; q < end; ++q) {
        if (*q < '0' || *q > '9') {
            out.tag = invalid_tag; out.val = 0; return out;
        }
    }
    while (p < end && *p == '0') ++p;
    if (p == end) {
        out.tag = 0; out.val = 0; return out;
    }
    size_t dlen = (size_t)(end - p);
    if (dlen <= 19u) {
        uint64_t limit = neg ? ((uint64_t)INT64_MAX + 1ULL) : (uint64_t)INT64_MAX;
        uint64_t acc = 0ULL;
        int fits = 1;
        for (const uint8_t *q = p; q < end; ++q) {
            uint64_t d = (uint64_t)(*q - '0');
            if (acc > (limit - d) / 10ULL) { fits = 0; break; }
            acc = acc * 10ULL + d;
        }
        if (fits) {
            int64_t iv = neg
                ? (acc == ((uint64_t)INT64_MAX + 1ULL) ? INT64_MIN : -(int64_t)acc)
                : (int64_t)acc;
            out.tag = 0;
            out.val = s1_bi_sanitize_i64(iv);
            return out;
        }
    }
    /* Arbitrary-length BigInt decimal parse in base-10^9 chunks (no length cap). */
    static const uint32_t p10_u32[10] = {
        1u, 10u, 100u, 1000u, 10000u, 100000u, 1000000u, 10000000u, 100000000u, 1000000000u
    };
    uint32_t stk[16];
    uint32_t cap = 16u, len = 0u;
    uint32_t *limbs = stk;
    size_t pos = 0u;
    while (pos < dlen) {
        size_t chunk = dlen - pos;
        if (chunk > 9u) chunk = 9u;
        uint32_t v = 0u;
        for (size_t k = 0u; k < chunk; ++k) v = v * 10u + (uint32_t)(p[pos + k] - '0');
        uint64_t mul = (uint64_t)p10_u32[chunk];
        uint64_t carry = (uint64_t)v;
        for (uint32_t k = 0u; k < len; ++k) {
            uint64_t cur = (uint64_t)limbs[k] * mul + carry;
            limbs[k] = (uint32_t)(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
        }
        if (carry != 0ULL) {
            if (len == cap) {
                if (cap > UINT32_MAX / 2u) s1_oom_abort("s1_str_to_int");
                uint32_t ncap = cap * 2u;
                uint32_t *nl = (uint32_t *)malloc((size_t)ncap * sizeof(uint32_t));
                if (nl == NULL) s1_oom_abort("s1_str_to_int");
                memcpy(nl, limbs, (size_t)len * sizeof(uint32_t));
                if (limbs != stk) free(limbs);
                limbs = nl;
                cap = ncap;
            }
            limbs[len++] = (uint32_t)carry;
        }
        pos += chunk;
    }
    int64_t val = s1_bi_from_mag(neg ? -1 : 1, limbs, len);
    if (limbs != stk) free(limbs);
    out.tag = 0;
    out.val = val;
    return out;
}

S1Word s1_str_to_f64(int64_t str_ptr, int64_t invalid_tag) {
    S1Word out;
    const S1Str *s = s1_as_str(str_ptr);
    if (s->len <= 0) {
        out.tag = invalid_tag; out.val = 0; return out;
    }
    uint64_t bits = 0ULL;
    if (!s1_parse_f64_dec_bytes(s->bytes, (size_t)s->len, &bits)) {
        out.tag = invalid_tag; out.val = 0; return out;
    }
    out.tag = 0;
    out.val = (int64_t)bits;
    return out;
}

int64_t s1_port_push_lines(int64_t is_stderr, int64_t arr_ptr) {
    int fd = is_stderr ? 2 : 1;
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    for (int64_t i = 0; i < a->len; ++i) {
        const S1Str *s = s1_as_str(s1_arr_at(a, i));
        if (s->len > 0 && s1_os_write_all_fd(fd, s->bytes, (size_t)s->len) != 0) return -1;
        { char nl = '\n'; if (s1_os_write_all_fd(fd, &nl, 1u) != 0) return -1; }
    }
    return 0;
}

int64_t s1_arr_sum_i64(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t acc = 0;
    if (__builtin_expect(g_s1_bigint_active == 0, 1)) {
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t nxt;
            if (__builtin_expect(__builtin_add_overflow(acc, s1_arr_at(a, i), &nxt), 0)) {
                acc = s1_int_add_slow(acc, s1_arr_at(a, i));
                for (int64_t j = i + 1; j < a->len; ++j) {
                    int64_t sum = s1_int_add_slow(acc, s1_arr_at(a, j));
                    s1_int_drop(acc);
                    acc = sum;
                }
                return acc;
            }
            acc = nxt;
        }
        return s1_bi_sanitize_i64(acc);
    }
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t sum = s1_int_add_slow(acc, s1_arr_at(a, i));
        s1_int_drop(acc);
        acc = sum;
    }
    return acc;
}

double s1_arr_sum_f64(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    double acc = 0.0;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t bits = s1_arr_at(a, i);
        double d = 0.0;
        memcpy(&d, &bits, 8);
        acc += d;
    }
    return acc;
}

int64_t s1_arr_take(int64_t arr_ptr, int64_t n) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    n = s1_idx_clamp_i64(n);
    int64_t lim = n < 0 ? 0 : (n < a->len ? n : a->len);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < lim; ++i) {
        int64_t v = s1_arr_at(a, i);
        s1_dup_elem(v, erc);
        out = s1_arr_push_rc(out, v, (int64_t)erc);
    }
    return out;
}

typedef struct S1SortItem { int64_t key; int64_t val; int64_t idx; } S1SortItem;

static void s1_merge_sort_items(
    S1SortItem *arr, int64_t n, int64_t sort_kind, uint64_t fmask,
    const int64_t *desc, uint32_t key_rc, int64_t dir_desc
) {
    if (n <= 1) return;
    if ((uint64_t)n > SIZE_MAX / sizeof(S1SortItem)) s1_oom_abort("s1_merge_sort_items");
    S1SortItem *buf = (S1SortItem *)malloc((size_t)n * sizeof(S1SortItem));
    if (!buf) s1_oom_abort("s1_merge_sort_items");
    S1SortItem *src = arr, *dst = buf;
    for (int64_t width = 1; width < n; width <<= 1) {
        for (int64_t lo = 0; lo < n; lo += width << 1) {
            int64_t rem = n - lo;
            int64_t mid = rem > width ? lo + width : n;
            int64_t hi = rem > (width << 1) ? lo + (width << 1) : n;
            int64_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) {
                int c = s1_sort_key_cmp(src[i].key, src[j].key, sort_kind, fmask, desc, key_rc);
                if (dir_desc != 0) c = -c;
                if (c == 0) c = (src[i].idx > src[j].idx) - (src[i].idx < src[j].idx);
                if (c <= 0) dst[k++] = src[i++];
                else dst[k++] = src[j++];
            }
            while (i < mid) dst[k++] = src[i++];
            while (j < hi) dst[k++] = src[j++];
        }
        S1SortItem *sw = src; src = dst; dst = sw;
    }
    if (src != arr) memcpy(arr, src, (size_t)n * sizeof(S1SortItem));
    free(buf);
}

int64_t s1_arr_sort_by_dir_rc(int64_t arr_ptr, int64_t clo_ptr, int64_t key_flags, int64_t desc) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 1) {
        int64_t r = arr_ptr != 0 ? arr_ptr : s1_arr_empty();
        s1_rc_dup(r);
        return r;
    }
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    const int64_t *eq_desc = NULL;
    uint32_t key_rc;
    int64_t sort_kind;
    uint64_t fmask = 0ULL;
    if (key_flags > 15LL && (key_flags & 7LL) == S1_SORT_KIND_DESC) {
        eq_desc = (const int64_t *)(uintptr_t)(key_flags & ~7LL);
        key_rc = 1u;
        sort_kind = S1_SORT_KIND_VAL;
    } else {
        key_rc = (uint32_t)(key_flags & 1LL);
        sort_kind = (key_flags >> 1) & 15LL;
        fmask = (uint64_t)key_flags >> 5;
    }
    if ((uint64_t)a->len > SIZE_MAX / sizeof(S1SortItem)) s1_oom_abort("s1_arr_sort_by_dir_rc");
    S1SortItem *tmp = (S1SortItem *)malloc((size_t)a->len * sizeof(S1SortItem));
    if (!tmp) s1_oom_abort("s1_arr_sort_by_dir_rc");
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        tmp[i].key = fn(env, el);
        tmp[i].val = el;
        tmp[i].idx = i;
    }
    s1_merge_sort_items(tmp, a->len, sort_kind, fmask, eq_desc, key_rc, desc);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        if (key_rc) s1_rc_drop(tmp[i].key);
        else if (sort_kind != S1_SORT_KIND_F64 && g_s1_bigint_active != 0) s1_int_drop(tmp[i].key);
        s1_dup_elem(tmp[i].val, erc);
        out = s1_arr_push_rc(out, tmp[i].val, (int64_t)erc);
    }
    free(tmp);
    return out;
}

int64_t s1_arr_sort_by_rc(int64_t arr_ptr, int64_t clo_ptr, int64_t key_flags) {
    return s1_arr_sort_by_dir_rc(arr_ptr, clo_ptr, key_flags, 0);
}

int64_t s1_arr_sort_by(int64_t arr_ptr, int64_t clo_ptr) {
    return s1_arr_sort_by_dir_rc(arr_ptr, clo_ptr, (4LL << 1), 0);
}

int64_t s1_arr_where_map_rc(int64_t arr_ptr, int64_t clo_ptr, int64_t none_tag, int64_t out_rc) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        int64_t res = fn(env, el);
        if (s1_is_live_heap_obj(res)) {
            const S1RcHdr *rh = s1_chdr((const void *)(uintptr_t)res);
            if (s1_hdr_kind(rh) == S1_KIND_PAIR
                && !(s1_hdr_aux(rh) == S1_PAIR_NONE && s1_hdr_hi48(rh) == S1_PAIR_HI_RANGE)) {
                const int64_t *pw = (const int64_t *)(uintptr_t)res;
                if (pw[0] != none_tag) {
                    int keep_boxed = (out_rc & 2) != 0;
                    int64_t v = (!keep_boxed && pw[0] == 0) ? pw[1] : res;
                    int v_rc = (!keep_boxed && pw[0] == 0)
                        ? (((out_rc & 1) != 0) || s1_pair_w1_is_rc(rh, pw)) : 1;
                    s1_dup_elem(v, (uint32_t)v_rc);
                    out = s1_arr_push_rc(out, v, v_rc);
                }
                s1_rc_drop(res);
                continue;
            }
            /* Non-pair live heap value (callback never returns #none): transfer ownership directly. */
            out = s1_arr_push_rc(out, res, 1);
            continue;
        }
        /* Plain non-heap value (int, BigInt, f64, bool, or immortal rodata string): keep it. */
        {
            int v_rc = (out_rc != 0 || s1_is_live_rt_obj(res)) ? 1 : 0;
            out = s1_arr_push_rc(out, res, v_rc);
        }
    }
    return out;
}

S1Word s1_arr_find_map(int64_t arr_ptr, int64_t clo_ptr, int64_t none_tag, int64_t out_rc) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        int64_t res = fn(env, el);
        if (s1_is_live_heap_obj(res)) {
            const S1RcHdr *rh = s1_chdr((const void *)(uintptr_t)res);
            if (s1_hdr_kind(rh) == S1_KIND_PAIR
                && !(s1_hdr_aux(rh) == S1_PAIR_NONE && s1_hdr_hi48(rh) == S1_PAIR_HI_RANGE)) {
                const int64_t *pw = (const int64_t *)(uintptr_t)res;
                int64_t tag = pw[0];
                int64_t val = pw[1];
                if (tag != none_tag) {
                    int v_rc = (out_rc != 0) || s1_pair_w1_is_rc(rh, pw);
                    s1_dup_elem(val, (uint32_t)v_rc);
                    s1_rc_drop(res);
                    S1Word w = {tag, val};
                    return w;
                }
                s1_rc_drop(res);
                continue;
            }
            /* Non-pair live heap value (callback never returns #none): return directly. */
            S1Word w = {0, res};
            return w;
        }
        /* Plain non-heap value (int, BigInt, f64, bool, or immortal rodata string): return directly. */
        {
            S1Word w = {0, res};
            return w;
        }
    }
    S1Word w = {none_tag, 0};
    return w;
}

S1Word s1_arr_only_pred(int64_t arr_ptr, int64_t clo_ptr, int64_t none_tag, int64_t multi_tag) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t hits = 0;
    int64_t hit_el = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        if (fn(env, el) != 0) {
            hits++;
            if (hits == 1) {
                hit_el = el;
            } else {
                S1Word w = {multi_tag, 0};
                return w;
            }
        }
    }
    if (hits == 1) {
        s1_dup_elem(hit_el, erc);
        S1Word w = {0, hit_el};
        return w;
    }
    S1Word w = {none_tag, 0};
    return w;
}

int64_t s1_arr_partition(int64_t arr_ptr, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo1 fn = (S1Clo1)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t yes_a = s1_arr_empty();
    int64_t no_a = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        int64_t keep = fn(env, el);
        s1_dup_elem(el, erc);
        if (keep != 0) yes_a = s1_arr_push_rc(yes_a, el, (int64_t)erc);
        else no_a = s1_arr_push_rc(no_a, el, (int64_t)erc);
    }
    int64_t tup = s1_box_alloc(2, 3);
    int64_t *ws = (int64_t *)(uintptr_t)tup;
    ws[0] = yes_a;
    ws[1] = no_a;
    return tup;
}

int64_t s1_pair_fst_or(int64_t tag, int64_t pair_ptr, int64_t fallback) {
    int64_t r = fallback;
    if (tag == 0 && pair_ptr != 0) {
        if (s1_is_heap_ptr(pair_ptr)
            && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)pair_ptr)) == S1_KIND_PAIR) {
            r = ((const int64_t *)(uintptr_t)pair_ptr)[0];
        } else {
            r = pair_ptr;
        }
    }
    if (s1_is_heap_ptr(r)) s1_rc_dup(r);
    else if (g_s1_bigint_active != 0) s1_int_dup(r);
    return r;
}

int64_t s1_pair_snd_or(int64_t tag, int64_t pair_ptr, int64_t fallback) {
    int64_t r = fallback;
    if (tag == 0 && pair_ptr != 0) {
        if (s1_is_heap_ptr(pair_ptr)
            && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)pair_ptr)) == S1_KIND_PAIR) {
            const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)pair_ptr);
            const int64_t *pw = (const int64_t *)(uintptr_t)pair_ptr;
            r = pw[1];
            s1_dup_elem(r, (uint32_t)s1_pair_w1_is_rc(h, pw));
            return r;
        }
    }
    if (s1_is_heap_ptr(r)) s1_rc_dup(r);
    else if (g_s1_bigint_active != 0) s1_int_dup(r);
    return r;
}

int64_t s1_arr_drop(int64_t arr_ptr, int64_t n) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    n = s1_idx_clamp_i64(n);
    int64_t start = n < 0 ? 0 : (n > a->len ? a->len : n);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty();
    for (int64_t i = start; i < a->len; ++i) {
        int64_t v = s1_arr_at(a, i);
        s1_dup_elem(v, erc);
        out = s1_arr_push_rc(out, v, (int64_t)erc);
    }
    return out;
}

static int64_t s1_map_keys_rec(const S1MapNode *n, int64_t out, uint32_t key_rc) {
    if (!n) return out;
    out = s1_map_keys_rec(n->left, out, key_rc);
    s1_dup_elem(n->key, key_rc);
    out = s1_arr_push_rc(out, n->key, (int64_t)key_rc);
    out = s1_map_keys_rec(n->right, out, key_rc);
    return out;
}

int64_t s1_map_to_keys_arr(int64_t map_ptr) {
    const S1MapNode *m = (const S1MapNode *)(uintptr_t)map_ptr;
    uint32_t key_rc = m != NULL ? (s1_m_flags(m) & 1u) : 0u;
    return s1_map_keys_rec(m, s1_arr_empty(), key_rc);
}

static int64_t s1_map_vals_rec(const S1MapNode *n, int64_t out, uint32_t val_rc) {
    if (!n) return out;
    out = s1_map_vals_rec(n->left, out, val_rc);
    s1_dup_elem(n->val, val_rc);
    out = s1_arr_push_rc(out, n->val, (int64_t)val_rc);
    out = s1_map_vals_rec(n->right, out, val_rc);
    return out;
}

int64_t s1_map_to_vals_arr(int64_t map_ptr) {
    const S1MapNode *m = (const S1MapNode *)(uintptr_t)map_ptr;
    uint32_t val_rc = m != NULL ? ((s1_m_flags(m) >> 1) & 1u) : 0u;
    return s1_map_vals_rec(m, s1_arr_empty(), val_rc);
}

int64_t s1_str_empty(void) { return (int64_t)(uintptr_t)g_empty_str_ptr; }

int64_t s1_str_slice_cp(int64_t sp, int64_t lo, int64_t hi) { return s1_str_slice(sp, lo, hi); }

int64_t s1_from_codepoint(int64_t cp) {
    if (cp < 0 || cp > 0x10FFFF) return s1_str_empty();
    return s1_str_from_codepoint(cp);
}

int64_t s1_arr_domain(int64_t ap) {
    if (ap != 0 && s1_is_live_heap_obj(ap)) {
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)ap);
        if (s1_hdr_kind(h) == S1_KIND_MAP_NODE) return s1_map_to_keys_arr(ap);
    }
    int64_t n = ap ? *(const int64_t *)(uintptr_t)ap : 0;
    if (n < 0) n = 0;
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < n; ++i) out = s1_arr_push_rc(out, i, 0);
    return out;
}

/* --- 8. Extended Runtime: Structural Equality, Membership, Streams, Math, Codecs & Dynamic Dispatch --- */

int64_t s1_arr_unbox_tagged_rc(int64_t a_ptr, int64_t out_elem_rc) {
    if (a_ptr == 0) return s1_arr_empty();
    const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
    int64_t len = a->len;
    if (len <= 0) return s1_arr_empty();
    uint32_t in_rc = s1_arr_elem_rc(a);
    uint32_t out_rc = out_elem_rc != 0 ? 1u : 0u;
    if (__builtin_expect(in_rc == 0u && out_rc == 0u, 1)) {
        s1_rc_dup(a_ptr);
        return a_ptr;
    }
    S1Arr *na = s1_arr_alloc_flat(len, s1_arr_next_cap(len), out_rc, 0u);
    int64_t *dst = na->u.f.data;
    if (__builtin_expect((s1_chdr(a)->meta & S1_ARR_META_FLAT) != 0u, 1)) {
        const int64_t *src = a->u.f.data;
        for (int64_t i = 0; i < len; ++i) {
            int64_t pw = src[i];
            int64_t val = (in_rc != 0u && pw != 0
                           && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)pw)) == S1_KIND_PAIR)
                ? ((const int64_t *)(uintptr_t)pw)[1]
                : pw;
            s1_dup_elem(val, out_rc);
            dst[i] = val;
        }
    } else {
        for (int64_t i = 0; i < len; ++i) {
            int64_t pw = s1_arr_at(a, i);
            int64_t val = (in_rc != 0u && pw != 0
                           && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)pw)) == S1_KIND_PAIR)
                ? ((const int64_t *)(uintptr_t)pw)[1]
                : pw;
            s1_dup_elem(val, out_rc);
            dst[i] = val;
        }
    }
    return (int64_t)(uintptr_t)na;
}
static S1_NOINLINE int64_t s1_int_to_dec_bi(int64_t x) {
    S1BiView v;
    s1_bi_view(x, &v);
    if (v.sign == 0 || v.len == 0u) {
        S1Str *z = s1_str_alloc_ascii(1);
        z->bytes[0] = '0';
        return (int64_t)(uintptr_t)z;
    }
    uint32_t *mag = (uint32_t *)malloc((size_t)v.len * sizeof(uint32_t));
    if (!mag) s1_oom_abort("s1_int_to_base");
    memcpy(mag, v.limbs, (size_t)v.len * sizeof(uint32_t));
    uint32_t mlen = v.len;
    size_t cap = (size_t)mlen * 10u + 8u;
    char *rev = (char *)malloc(cap);
    if (!rev) s1_oom_abort("s1_int_to_base");
    size_t rlen = 0u;
    while (mlen > 0u) {
        uint64_t rem = 0ULL;
        for (uint32_t i = mlen; i > 0u; --i) {
            uint64_t cur = (rem << 32) | (uint64_t)mag[i - 1u];
            mag[i - 1u] = (uint32_t)(cur / 1000000000ULL);
            rem = cur % 1000000000ULL;
        }
        while (mlen > 0u && mag[mlen - 1u] == 0u) mlen -= 1u;
        uint32_t chunk = (uint32_t)rem;
        for (int d = 0; d < 9; ++d) {
            if (mlen == 0u && chunk == 0u && rlen > 0u) break;
            rev[rlen++] = (char)('0' + (chunk % 10u));
            chunk /= 10u;
            if (mlen == 0u && chunk == 0u) break;
        }
    }
    if (v.sign < 0) rev[rlen++] = '-';
    S1Str *s = s1_str_alloc_ascii((int64_t)rlen);
    for (size_t i = 0u; i < rlen; ++i) s->bytes[i] = (uint8_t)rev[rlen - 1u - i];
    free(rev);
    free(mag);
    return (int64_t)(uintptr_t)s;
}

static const char g_s1_dec_pairs[201] =
    "0001020304050607080910111213141516171819"
    "2021222324252627282930313233343536373839"
    "4041424344454647484950515253545556575859"
    "6061626364656667686970717273747576777879"
    "8081828384858687888990919293949596979899";

static S1_NOINLINE int64_t s1_int_to_dec_general(int64_t x) {
    char buf[32];
    buf[24] = '\0';
    char *p = buf + 24;
    uint64_t u = x < 0 ? (0ULL - (uint64_t)x) : (uint64_t)x;
    while (u >= 100u) {
        uint64_t q = u / 100u;
        uint32_t r = (uint32_t)(u - q * 100u) * 2u;
        p -= 2;
        p[0] = g_s1_dec_pairs[r];
        p[1] = g_s1_dec_pairs[r + 1u];
        u = q;
    }
    if (u >= 10u) {
        uint32_t r = (uint32_t)u * 2u;
        p -= 2;
        p[0] = g_s1_dec_pairs[r];
        p[1] = g_s1_dec_pairs[r + 1u];
    } else {
        *--p = (char)('0' + u);
    }
    if (x < 0) *--p = '-';
    int64_t n = (int64_t)((buf + 24) - p);
    S1Str *s = s1_str_alloc_ascii(n);
    if (__builtin_expect(n <= 7, 1)) {
        memcpy(s->bytes, p, 8u);
    } else {
        memcpy(s->bytes, p, (size_t)n);
    }
    return (int64_t)(uintptr_t)s;
}

int64_t s1_int_to_dec(int64_t x) {
    if (__builtin_expect((uint64_t)x < 100u, 1)) {
        S1Str *s = (S1Str *)s1_cache_pop(&g_s1_node_hot[2u], &g_s1_node_slab[2u]);
        if (__builtin_expect(s == NULL, 0)) return s1_int_to_dec_general(x);
        s1_hdr(s)->meta = s1_meta_pack(S1_KIND_STR, 0u, 2u) | S1_STR_META_ASCII;
        if (x < 10) {
            s->len = 1;
            s->bytes[0] = (uint8_t)('0' + x);
            s->bytes[1] = 0u;
        } else {
            uint32_t r = (uint32_t)x * 2u;
            s->len = 2;
            s->bytes[0] = (uint8_t)g_s1_dec_pairs[r];
            s->bytes[1] = (uint8_t)g_s1_dec_pairs[r + 1u];
            s->bytes[2] = 0u;
        }
        return (int64_t)(uintptr_t)s;
    }
    if (__builtin_expect(g_s1_bigint_active != 0 && s1_is_bi(x), 0)) {
        return s1_int_to_dec_bi(x);
    }
    return s1_int_to_dec_general(x);
}

static int64_t s1_str_from_cstr(const char *cs);

int64_t s1_f64_bits_to_str(int64_t bits) {
    double d = s1_f64_from_bits(bits);
    uint64_t u = 0ULL;
    memcpy(&u, &d, sizeof(u));
    uint64_t abs_u = u & 0x7FFFFFFFFFFFFFFFULL;
    if (abs_u > 0x7FF0000000000000ULL) return s1_str_from_cstr("NaN");
    if (abs_u == 0x7FF0000000000000ULL) return s1_str_from_cstr((u >> 63) ? "-inf" : "inf");
    if (abs_u == 0ULL) return s1_str_from_cstr((u >> 63) ? "-0" : "0");
    /* Pure-C99 exact Dragon4 shortest-roundtrip decimal formatter (locale-independent, zero libm/snprintf). */
    int neg = (int)(u >> 63);
    int biased = (int)((u >> 52) & 0x7FFULL);
    uint64_t frac = u & 0x000FFFFFFFFFFFFFULL;
    uint64_t mant, minus_v, plus_v;
    int exp2;
    int inclusive = ((frac & 1ULL) == 0ULL);
    if (biased == 0) {
        mant = frac << 1;
        minus_v = 1ULL;
        plus_v = 1ULL;
        exp2 = -1075;
    } else {
        uint64_t raw_mant = (1ULL << 52) | frac;
        int raw_exp = biased - 1075;
        if (frac == 0ULL && biased > 1) {
            mant = raw_mant << 2;
            minus_v = 1ULL;
            plus_v = 2ULL;
            exp2 = raw_exp - 2;
        } else {
            mant = raw_mant << 1;
            minus_v = 1ULL;
            plus_v = 1ULL;
            exp2 = raw_exp - 1;
        }
    }
    S1Ubig rem, mi, pl, scale;
    s1_ubig_set_u64(&rem, mant);
    s1_ubig_set_u64(&mi, minus_v);
    s1_ubig_set_u64(&pl, plus_v);
    s1_ubig_set_u64(&scale, 1ULL);
    if (exp2 > 0) {
        s1_ubig_shl_inplace(&rem, (uint32_t)exp2);
        s1_ubig_shl_inplace(&mi, (uint32_t)exp2);
        s1_ubig_shl_inplace(&pl, (uint32_t)exp2);
    } else if (exp2 < 0) {
        s1_ubig_shl_inplace(&scale, (uint32_t)(-exp2));
    }
    S1Ubig upper = rem;
    s1_ubig_add_inplace(&upper, &pl);
    int bl_diff = s1_ubig_bitlen(&upper) - s1_ubig_bitlen(&scale) - 1;
    int k;
    if (bl_diff >= 0) {
        k = (int)(((int64_t)bl_diff * 1233LL) / 4096LL);
    } else {
        k = (int)((((int64_t)bl_diff * 1234LL) - 4095LL) / 4096LL);
    }
    if (k > 1) {
        s1_ubig_mul_pow10(&scale, (uint32_t)(k - 1));
    } else if (k < 1) {
        uint32_t up = (uint32_t)(1 - k);
        s1_ubig_mul_pow10(&rem, up);
        s1_ubig_mul_pow10(&mi, up);
        s1_ubig_mul_pow10(&pl, up);
    }
    for (;;) {
        S1Ubig up_cur = rem;
        s1_ubig_add_inplace(&up_cur, &pl);
        S1Ubig sc10 = scale;
        s1_ubig_mul_u32_add(&sc10, 10u, 0u);
        int c_hi = s1_ubig_cmp(&up_cur, &sc10);
        if (inclusive ? (c_hi >= 0) : (c_hi > 0)) {
            scale = sc10;
            k += 1;
            continue;
        }
        int c_lo = s1_ubig_cmp(&up_cur, &scale);
        if (inclusive ? (c_lo < 0) : (c_lo <= 0)) {
            s1_ubig_mul_u32_add(&rem, 10u, 0u);
            s1_ubig_mul_u32_add(&mi, 10u, 0u);
            s1_ubig_mul_u32_add(&pl, 10u, 0u);
            k -= 1;
            continue;
        }
        break;
    }
    char digs[24];
    int ndigs = 0;
    for (;;) {
        uint32_t q = 0u;
        while (s1_ubig_cmp(&rem, &scale) >= 0) {
            s1_ubig_sub_inplace(&rem, &scale);
            q += 1u;
        }
        int cl = s1_ubig_cmp(&rem, &mi);
        int low = inclusive ? (cl <= 0) : (cl < 0);
        S1Ubig rp = rem;
        s1_ubig_add_inplace(&rp, &pl);
        int ch = s1_ubig_cmp(&rp, &scale);
        int high = inclusive ? (ch >= 0) : (ch > 0);
        if (low || high) {
            if (high && !low) {
                q += 1u;
            } else if (low && high) {
                S1Ubig rem2 = rem;
                s1_ubig_shl_inplace(&rem2, 1u);
                int cm = s1_ubig_cmp(&rem2, &scale);
                if (cm > 0 || (cm == 0 && (q & 1u) != 0u)) q += 1u;
            }
            digs[ndigs++] = (char)('0' + q);
            break;
        }
        digs[ndigs++] = (char)('0' + q);
        if (ndigs >= 20) break;
        s1_ubig_mul_u32_add(&rem, 10u, 0u);
        s1_ubig_mul_u32_add(&mi, 10u, 0u);
        s1_ubig_mul_u32_add(&pl, 10u, 0u);
    }
    while (ndigs > 1 && digs[ndigs - 1] == '0') ndigs -= 1;
    char buf[64];
    int pos = 0;
    if (neg) buf[pos++] = '-';
    int exp10 = k - 1;
    if (exp10 >= -4 && exp10 <= 15) {
        if (k <= 0) {
            buf[pos++] = '0';
            buf[pos++] = '.';
            for (int z = 0; z < -k; ++z) buf[pos++] = '0';
            for (int j = 0; j < ndigs; ++j) buf[pos++] = digs[j];
        } else if (k >= ndigs) {
            for (int j = 0; j < ndigs; ++j) buf[pos++] = digs[j];
            for (int z = 0; z < k - ndigs; ++z) buf[pos++] = '0';
        } else {
            for (int j = 0; j < k; ++j) buf[pos++] = digs[j];
            buf[pos++] = '.';
            for (int j = k; j < ndigs; ++j) buf[pos++] = digs[j];
        }
    } else {
        buf[pos++] = digs[0];
        if (ndigs > 1) {
            buf[pos++] = '.';
            for (int j = 1; j < ndigs; ++j) buf[pos++] = digs[j];
        }
        buf[pos++] = 'e';
        int ae = exp10;
        if (ae < 0) { buf[pos++] = '-'; ae = -ae; }
        char ebuf[16];
        int en = 0;
        do { ebuf[en++] = (char)('0' + (ae % 10)); ae /= 10; } while (ae > 0);
        while (en > 0) buf[pos++] = ebuf[--en];
    }
    S1Str *s = s1_str_alloc_ascii((int64_t)pos);
    memcpy(s->bytes, buf, (size_t)pos);
    return (int64_t)(uintptr_t)s;
}

int64_t s1_bin_is_big_endian(void) {
    uint16_t probe = 1u;
    return (*(const uint8_t *)&probe) == 0u ? 1 : 0;
}

int64_t s1_heap_live_objects(void) { return s1_exact_live_objects(); }
int64_t s1_heap_alloc_bytes(void) { return g_s1_alloc_bytes; }

#define S1_PMU_OK 0
#define S1_PMU_ERR_UNAVAILABLE (-1)
#define S1_PMU_ERR_MULTIPLEXED (-2)
#define S1_PMU_KIND_ELAPSED_NS 8

#ifdef __linux__
#define S1_PMU_MAX_SLOTS 64u
typedef struct S1PmuSlot {
    int fd;
    int running;
    int reset_on_next_start;
    uint32_t gen;
    int64_t kind;
    uint64_t base_enabled;
    uint64_t base_running;
    uint64_t last_enabled;
    uint64_t last_running;
} S1PmuSlot;
static S1PmuSlot g_s1_pmu_slots[S1_PMU_MAX_SLOTS];
static int g_s1_pmu_init = 0;

static int s1_pmu_env_disabled(void) {
    const char *v = getenv("ZED_PMU_DISABLE");
    return v != NULL && v[0] != '\0' && strcmp(v, "0") != 0 && strcmp(v, "false") != 0;
}

static void s1_pmu_init_once(void) {
    if (g_s1_pmu_init) return;
    g_s1_pmu_init = 1;
    for (size_t i = 0u; i < S1_PMU_MAX_SLOTS; ++i) {
        g_s1_pmu_slots[i].fd = -1;
        g_s1_pmu_slots[i].running = 0;
        g_s1_pmu_slots[i].reset_on_next_start = 0;
        g_s1_pmu_slots[i].gen = 1u;
        g_s1_pmu_slots[i].kind = -1;
        g_s1_pmu_slots[i].base_enabled = 0ULL;
        g_s1_pmu_slots[i].base_running = 0ULL;
        g_s1_pmu_slots[i].last_enabled = 0ULL;
        g_s1_pmu_slots[i].last_running = 0ULL;
    }
}

static void s1_pmu_atexit_close(void) {
    if (!g_s1_pmu_init) return;
    for (size_t i = 0u; i < S1_PMU_MAX_SLOTS; ++i) {
        if (g_s1_pmu_slots[i].fd >= 0) {
            (void)close(g_s1_pmu_slots[i].fd);
            g_s1_pmu_slots[i].fd = -1;
            g_s1_pmu_slots[i].running = 0;
            g_s1_pmu_slots[i].reset_on_next_start = 0;
            g_s1_pmu_slots[i].base_enabled = 0ULL;
            g_s1_pmu_slots[i].base_running = 0ULL;
            g_s1_pmu_slots[i].last_enabled = 0ULL;
            g_s1_pmu_slots[i].last_running = 0ULL;
        }
    }
}

static S1PmuSlot *s1_pmu_lookup(int64_t handle) {
    if (!g_s1_pmu_init || handle <= 0) return NULL;
    uint64_t u = (uint64_t)handle;
    uint32_t idx1 = (uint32_t)(u & 0xFFFFu);
    uint32_t gen = (uint32_t)(u >> 16);
    if (idx1 == 0u || idx1 > S1_PMU_MAX_SLOTS || gen == 0u) return NULL;
    S1PmuSlot *sl = &g_s1_pmu_slots[idx1 - 1u];
    if (sl->fd < 0 || sl->gen != gen) return NULL;
    return sl;
}

static void s1_pmu_snapshot_baseline(S1PmuSlot *sl) {
    uint64_t buf[3] = { 0ULL, 0ULL, 0ULL };
    for (;;) {
        ssize_t n = read(sl->fd, buf, sizeof(buf));
        if (n < 0 && errno == EINTR) continue;
        if (n == (ssize_t)sizeof(buf)) {
            sl->base_enabled = buf[1];
            sl->base_running = buf[2];
        }
        break;
    }
}

static int s1_pmu_read_raw(
    int64_t handle,
    int64_t *out_val,
    uint64_t *out_enabled,
    uint64_t *out_running
) {
    S1PmuSlot *sl = s1_pmu_lookup(handle);
    if (sl == NULL) return S1_PMU_ERR_UNAVAILABLE;
    uint64_t buf[3] = { 0ULL, 0ULL, 0ULL };
    for (;;) {
        ssize_t n = read(sl->fd, buf, sizeof(buf));
        if (n < 0) {
            if (errno == EINTR) continue;
            return S1_PMU_ERR_UNAVAILABLE;
        }
        if (n != (ssize_t)sizeof(buf)) return S1_PMU_ERR_UNAVAILABLE;
        break;
    }
    uint64_t val = buf[0];
    uint64_t time_enabled = buf[1] >= sl->base_enabled ? (buf[1] - sl->base_enabled) : buf[1];
    uint64_t time_running = buf[2] >= sl->base_running ? (buf[2] - sl->base_running) : buf[2];
    sl->last_enabled = time_enabled;
    sl->last_running = time_running;
    if (out_enabled != NULL) *out_enabled = time_enabled;
    if (out_running != NULL) *out_running = time_running;
    if (time_running < time_enabled) return S1_PMU_ERR_MULTIPLEXED;
    if (out_val != NULL) {
        *out_val = val > (uint64_t)INT64_MAX ? INT64_MAX : (int64_t)val;
    }
    return S1_PMU_OK;
}
#endif

S1Word s1_pmu_classify_sample(
    int64_t fd_ok,
    uint64_t val,
    uint64_t time_enabled,
    uint64_t time_running,
    int64_t unavail_tag,
    int64_t mux_tag
) {
    S1Word out;
    if (fd_ok == 0) {
        out.tag = unavail_tag; out.val = 0; return out;
    }
    if (time_running < time_enabled) {
        out.tag = mux_tag; out.val = 0; return out;
    }
    out.tag = 0;
    out.val = val > (uint64_t)INT64_MAX ? INT64_MAX : (int64_t)val;
    return out;
}

int64_t s1_pmu_open(int64_t kind) {
#ifdef __linux__
    if (s1_pmu_env_disabled()) return -1;
    uint32_t ev_type = PERF_TYPE_HARDWARE;
    uint64_t ev_cfg = 0ULL;
    int excl_khv = 1;
    switch (kind) {
        case 0: ev_cfg = PERF_COUNT_HW_INSTRUCTIONS; break;
        case 1: ev_cfg = PERF_COUNT_HW_CPU_CYCLES; break;
        case 2: ev_cfg = PERF_COUNT_HW_BRANCH_MISSES; break;
        case 3: ev_cfg = PERF_COUNT_HW_CACHE_MISSES; break;
        case 4: ev_cfg = PERF_COUNT_HW_CACHE_REFERENCES; break;
        case 5: ev_cfg = PERF_COUNT_HW_BRANCH_INSTRUCTIONS; break;
        case 6: ev_cfg = PERF_COUNT_HW_BUS_CYCLES; break;
        case 7: ev_cfg = PERF_COUNT_HW_REF_CPU_CYCLES; break;
        case S1_PMU_KIND_ELAPSED_NS:
            ev_type = PERF_TYPE_SOFTWARE;
            ev_cfg = PERF_COUNT_SW_TASK_CLOCK;
            excl_khv = 0;
            break;
        default: return -1;
    }
    s1_pmu_init_once();
    if (!g_atexit_reg) { g_atexit_reg = 1; atexit(s1_rc_atexit); }
    size_t free_idx = S1_PMU_MAX_SLOTS;
    for (size_t i = 0u; i < S1_PMU_MAX_SLOTS; ++i) {
        if (g_s1_pmu_slots[i].fd < 0) { free_idx = i; break; }
    }
    if (free_idx == S1_PMU_MAX_SLOTS) return -1;
    struct perf_event_attr attr;
    memset(&attr, 0, sizeof(attr));
    attr.type = ev_type;
    attr.size = (uint32_t)sizeof(attr);
    attr.config = ev_cfg;
    attr.read_format = PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING;
    attr.disabled = 1;
    attr.exclude_kernel = excl_khv ? 1u : 0u;
    attr.exclude_hv = excl_khv ? 1u : 0u;
    unsigned long flags = 0UL;
#ifdef PERF_FLAG_FD_CLOEXEC
    flags = PERF_FLAG_FD_CLOEXEC;
#endif
    long fd = syscall(SYS_perf_event_open, &attr, (pid_t)0, -1, -1, flags);
    if (fd < 0 && errno == EINVAL && excl_khv) {
        attr.exclude_hv = 0u;
        fd = syscall(SYS_perf_event_open, &attr, (pid_t)0, -1, -1, flags);
    }
    if (fd < 0) return -1;
#ifndef PERF_FLAG_FD_CLOEXEC
    (void)fcntl((int)fd, F_SETFD, FD_CLOEXEC);
#endif
    (void)ioctl((int)fd, PERF_EVENT_IOC_RESET, 0);
    S1PmuSlot *sl = &g_s1_pmu_slots[free_idx];
    sl->fd = (int)fd;
    sl->running = 0;
    sl->reset_on_next_start = 0;
    sl->kind = kind;
    sl->base_enabled = 0ULL;
    sl->base_running = 0ULL;
    sl->last_enabled = 0ULL;
    sl->last_running = 0ULL;
    if (sl->gen == 0u) sl->gen = 1u;
    return ((int64_t)sl->gen << 16) | (int64_t)(free_idx + 1u);
#else
    (void)kind;
    return -1;
#endif
}

int64_t s1_pmu_start(int64_t handle) {
#ifdef __linux__
    S1PmuSlot *sl = s1_pmu_lookup(handle);
    if (sl == NULL) return -1;
    if (sl->reset_on_next_start) {
        if (ioctl(sl->fd, PERF_EVENT_IOC_RESET, 0) < 0) return -1;
        s1_pmu_snapshot_baseline(sl);
        sl->reset_on_next_start = 0;
    }
    if (ioctl(sl->fd, PERF_EVENT_IOC_ENABLE, 0) < 0) return -1;
    sl->running = 1;
    return 0;
#else
    (void)handle;
    return -1;
#endif
}

int64_t s1_pmu_stop(int64_t handle) {
#ifdef __linux__
    S1PmuSlot *sl = s1_pmu_lookup(handle);
    if (sl == NULL) return -1;
    if (ioctl(sl->fd, PERF_EVENT_IOC_DISABLE, 0) < 0) return -1;
    sl->running = 0;
    sl->reset_on_next_start = 0;
    return 0;
#else
    (void)handle;
    return -1;
#endif
}

int64_t s1_pmu_reset(int64_t handle) {
#ifdef __linux__
    S1PmuSlot *sl = s1_pmu_lookup(handle);
    if (sl == NULL) return -1;
    if (ioctl(sl->fd, PERF_EVENT_IOC_RESET, 0) < 0) return -1;
    s1_pmu_snapshot_baseline(sl);
    sl->reset_on_next_start = 0;
    sl->last_enabled = 0ULL;
    sl->last_running = 0ULL;
    return 0;
#else
    (void)handle;
    return -1;
#endif
}

int64_t s1_pmu_close(int64_t handle) {
#ifdef __linux__
    S1PmuSlot *sl = s1_pmu_lookup(handle);
    if (sl == NULL) return -1;
    int fd = sl->fd;
    sl->fd = -1;
    sl->running = 0;
    sl->reset_on_next_start = 0;
    sl->kind = -1;
    sl->base_enabled = 0ULL;
    sl->base_running = 0ULL;
    sl->last_enabled = 0ULL;
    sl->last_running = 0ULL;
    sl->gen = (sl->gen >= 0x7FFFFFFFu) ? 1u : (sl->gen + 1u);
    return close(fd) == 0 ? 0 : -1;
#else
    (void)handle;
    return -1;
#endif
}

int64_t s1_pmu_delta(int64_t a, int64_t b) { return b - a; }

int64_t s1_pmu_read(int64_t handle) {
#ifdef __linux__
    int64_t val = 0;
    int st = s1_pmu_read_raw(handle, &val, NULL, NULL);
    if (st == S1_PMU_OK) return val;
    return (int64_t)st;
#else
    (void)handle;
    return -1;
#endif
}

int64_t s1_pmu_stop_read(int64_t handle) {
#ifdef __linux__
    S1PmuSlot *sl = s1_pmu_lookup(handle);
    if (sl == NULL) return -1;
    if (ioctl(sl->fd, PERF_EVENT_IOC_DISABLE, 0) < 0) return -1;
    sl->running = 0;
    sl->reset_on_next_start = 1;
    int64_t val = 0;
    int st = s1_pmu_read_raw(handle, &val, NULL, NULL);
    if (st == S1_PMU_OK) return val;
    return (int64_t)st;
#else
    (void)handle;
    return -1;
#endif
}

S1Word s1_pmu_open_tagged(int64_t kind, int64_t unavail_tag) {
    S1Word out;
    int64_t h = s1_pmu_open(kind);
    if (h < 0) { out.tag = unavail_tag; out.val = 0; return out; }
    out.tag = 0; out.val = h; return out;
}

S1Word s1_pmu_start_tagged(int64_t handle, int64_t unavail_tag) {
    S1Word out;
    if (s1_pmu_start(handle) < 0) { out.tag = unavail_tag; out.val = 0; return out; }
    out.tag = 0; out.val = 0; return out;
}

S1Word s1_pmu_stop_tagged(int64_t handle, int64_t unavail_tag) {
    S1Word out;
    if (s1_pmu_stop(handle) < 0) { out.tag = unavail_tag; out.val = 0; return out; }
    out.tag = 0; out.val = 0; return out;
}

S1Word s1_pmu_reset_tagged(int64_t handle, int64_t unavail_tag) {
    S1Word out;
    if (s1_pmu_reset(handle) < 0) { out.tag = unavail_tag; out.val = 0; return out; }
    out.tag = 0; out.val = 0; return out;
}

S1Word s1_pmu_close_tagged(int64_t handle, int64_t unavail_tag) {
    S1Word out;
    if (s1_pmu_close(handle) < 0) { out.tag = unavail_tag; out.val = 0; return out; }
    out.tag = 0; out.val = 0; return out;
}

S1Word s1_pmu_read_tagged(int64_t handle, int64_t unavail_tag, int64_t mux_tag) {
#ifdef __linux__
    int64_t val = 0;
    uint64_t t_en = 0ULL, t_run = 0ULL;
    int st = s1_pmu_read_raw(handle, &val, &t_en, &t_run);
    if (st == S1_PMU_ERR_UNAVAILABLE) {
        S1Word out = { unavail_tag, 0 };
        return out;
    }
    return s1_pmu_classify_sample(1, (uint64_t)val, t_en, t_run, unavail_tag, mux_tag);
#else
    (void)handle; (void)mux_tag;
    S1Word out = { unavail_tag, 0 };
    return out;
#endif
}

S1Word s1_pmu_stop_read_tagged(int64_t handle, int64_t unavail_tag, int64_t mux_tag) {
#ifdef __linux__
    S1PmuSlot *sl = s1_pmu_lookup(handle);
    if (sl == NULL) {
        S1Word out = { unavail_tag, 0 };
        return out;
    }
    if (ioctl(sl->fd, PERF_EVENT_IOC_DISABLE, 0) < 0) {
        S1Word out = { unavail_tag, 0 };
        return out;
    }
    sl->running = 0;
    sl->reset_on_next_start = 1;
    return s1_pmu_read_tagged(handle, unavail_tag, mux_tag);
#else
    (void)handle; (void)mux_tag;
    S1Word out = { unavail_tag, 0 };
    return out;
#endif
}

static int s1_val_eq_scalar_vs_rc_mode(int64_t sc, int64_t rc, int expect_f64) {
    if (rc == 0) return expect_f64 ? s1_f64_bits_eq(sc, 0) : s1_scalar_eq(sc, 0);
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)rc);
    while (s1_hdr_kind(h) == S1_KIND_PAIR) {
        const int64_t *p = (const int64_t *)(uintptr_t)rc;
        if (!s1_pair_is_tagged_union_shape(h)) return 0;
        int64_t tag = p[0];
        int w1_rc = s1_pair_w1_is_rc(h, p);
        if (tag == 0) {
            if (!w1_rc) {
                return expect_f64 ? s1_f64_bits_eq(sc, p[1]) : s1_scalar_eq(sc, p[1]);
            }
            rc = p[1];
            if (rc == 0) return expect_f64 ? s1_f64_bits_eq(sc, 0) : s1_scalar_eq(sc, 0);
            h = s1_chdr((const void *)(uintptr_t)rc);
            continue;
        }
        if (!w1_rc && s1_tag_is_na_scalar(tag)) {
            if (expect_f64 || tag == S1_TAG_NA_F64) return s1_f64_bits_eq(sc, p[1]);
            return s1_scalar_eq(sc, p[1]);
        }
        return 0;
    }
    return 0;
}

static int s1_val_eq_scalar_vs_rc(int64_t sc, int64_t rc) {
    return s1_val_eq_scalar_vs_rc_mode(sc, rc, 0);
}

static int64_t s1_val_eq_rc(int64_t a, int64_t b, int a_rc, int b_rc) {
    if (a == b) return 1;
    if (a_rc == 0 && b_rc == 0) return s1_scalar_eq(a, b) ? 1 : 0;
    S1ValFrame inl_stk[64];
    S1ValFrame *stk = inl_stk;
    size_t sp = 0u, cap = 64u;
    S1MapWalk inl_walk;
    int inl_walk_used = 0;
    int64_t ca = a, cb = b;
    int ca_rc = a_rc, cb_rc = b_rc;
    int have_pair = 1;
    int64_t res = 1;

    for (;;) {
        if (have_pair) {
            have_pair = 0;
            if (ca == cb) continue;
            if (ca_rc == 0 && cb_rc == 0) {
                if (!s1_scalar_eq(ca, cb)) { res = 0; goto done; }
                continue;
            }
            int abi = (ca_rc != 1) && s1_is_bi(ca);
            int bbi = (cb_rc != 1) && s1_is_bi(cb);
            if (abi || bbi) {
                int ah_b = !abi && (ca_rc == 1 ? (ca != 0) : (ca_rc == 0 ? 0 : s1_is_live_rt_obj(ca)));
                int bh_b = !bbi && (cb_rc == 1 ? (cb != 0) : (cb_rc == 0 ? 0 : s1_is_live_rt_obj(cb)));
                if (ah_b) {
                    if (!s1_val_eq_scalar_vs_rc(cb, ca)) { res = 0; goto done; }
                    continue;
                }
                if (bh_b) {
                    if (!s1_val_eq_scalar_vs_rc(ca, cb)) { res = 0; goto done; }
                    continue;
                }
                if (!s1_int_cmp_slow(ca, cb, 4)) { res = 0; goto done; }
                continue;
            }
            int ah = (ca_rc == 1) ? (ca != 0) : ((ca_rc == 0) ? 0 : s1_is_live_rt_obj(ca));
            int bh = (cb_rc == 1) ? (cb != 0) : ((cb_rc == 0) ? 0 : s1_is_live_rt_obj(cb));
            if (!ah || !bh) {
                if (ah) {
                    if (!s1_val_eq_scalar_vs_rc(cb, ca)) { res = 0; goto done; }
                    continue;
                }
                if (bh) {
                    if (!s1_val_eq_scalar_vs_rc(ca, cb)) { res = 0; goto done; }
                    continue;
                }
                res = 0;
                goto done;
            }
            const S1RcHdr *ha = s1_chdr((const void *)(uintptr_t)ca);
            const S1RcHdr *hb = s1_chdr((const void *)(uintptr_t)cb);
            uint32_t ka = s1_hdr_kind(ha), kb = s1_hdr_kind(hb);
            if (ka != kb) {
                if (ka == S1_KIND_PAIR) {
                    const int64_t *pa0 = (const int64_t *)(uintptr_t)ca;
                    if (s1_pair_is_tagged_union_shape(ha) && s1_pair_w1_is_rc(ha, pa0)
                        && s1_tag_matches_rc_obj(pa0[0], hb)) {
                        ca = pa0[1]; ca_rc = 1; have_pair = 1; continue;
                    }
                }
                if (kb == S1_KIND_PAIR) {
                    const int64_t *pb0 = (const int64_t *)(uintptr_t)cb;
                    if (s1_pair_is_tagged_union_shape(hb) && s1_pair_w1_is_rc(hb, pb0)
                        && s1_tag_matches_rc_obj(pb0[0], ha)) {
                        cb = pb0[1]; cb_rc = 1; have_pair = 1; continue;
                    }
                }
                res = 0;
                goto done;
            }
            if (ka == S1_KIND_STR) {
                if (s1_is_rat(ha) || s1_is_rat(hb)) {
                    if (!s1_is_rat(ha) || !s1_is_rat(hb)) { res = 0; goto done; }
                    const S1Rat *ra = (const S1Rat *)(uintptr_t)ca;
                    const S1Rat *rb = (const S1Rat *)(uintptr_t)cb;
                    if (!s1_scalar_eq(ra->num, rb->num) || !s1_scalar_eq(ra->den, rb->den)) { res = 0; goto done; }
                    continue;
                }
                if (s1_is_iset(ha) || s1_is_iset(hb)) {
                    if (!s1_is_iset(ha) || !s1_is_iset(hb)) { res = 0; goto done; }
                    const S1ISet *sa = (const S1ISet *)(uintptr_t)ca;
                    const S1ISet *sb = (const S1ISet *)(uintptr_t)cb;
                    if (sa->len != sb->len) { res = 0; goto done; }
                    if (g_s1_bigint_active == 0) {
                        if (sa->len != 0 && memcmp(sa->pairs, sb->pairs, (size_t)(sa->len * 2) * sizeof(int64_t)) != 0) {
                            res = 0; goto done;
                        }
                    } else {
                        for (int64_t i = 0; i < sa->len * 2; ++i) {
                            if (!s1_scalar_eq(sa->pairs[i], sb->pairs[i])) { res = 0; goto done; }
                        }
                    }
                    continue;
                }
                if (s1_hdr_aux(ha) == S1_AUX_BIGINT || s1_hdr_aux(hb) == S1_AUX_BIGINT) {
                    if (s1_hdr_aux(ha) != S1_AUX_BIGINT || s1_hdr_aux(hb) != S1_AUX_BIGINT) { res = 0; goto done; }
                    const S1BigInt *bia = (const S1BigInt *)(uintptr_t)ca;
                    const S1BigInt *bib = (const S1BigInt *)(uintptr_t)cb;
                    if (bia->sign != bib->sign || s1_bi_ucmp(bia->limbs, bia->len, bib->limbs, bib->len) != 0) {
                        res = 0; goto done;
                    }
                    continue;
                }
                if (!s1_str_eq(ca, cb)) { res = 0; goto done; }
                continue;
            }
            if (ka == S1_KIND_ARR) {
                const S1Arr *aa = (const S1Arr *)(uintptr_t)ca;
                const S1Arr *ab = (const S1Arr *)(uintptr_t)cb;
                if (aa->len != ab->len) { res = 0; goto done; }
                if (aa->len == 0) continue;
                if (s1_arr_is_packed_f32(aa) || s1_arr_is_packed_f32(ab)) {
                    if (!s1_arr_f32_eq_raw(aa, ab)) { res = 0; goto done; }
                    continue;
                }
                if (s1_arr_is_unboxed(aa) || s1_arr_is_unboxed(ab)) {
                    if (!s1_arr_unboxed_eq_desc_id(aa, ab, NULL, 0)) { res = 0; goto done; }
                    continue;
                }
                uint32_t erc_a = s1_arr_elem_rc(aa), erc_b = s1_arr_elem_rc(ab);
                if (!erc_a && !erc_b) {
                    if (g_s1_bigint_active == 0 && s1_arr_is_flat(aa) && s1_arr_is_flat(ab)) {
                        if (memcmp(aa->u.f.data, ab->u.f.data, (size_t)aa->len * sizeof(int64_t)) != 0) {
                            res = 0; goto done;
                        }
                        continue;
                    }
                    for (int64_t i = 0; i < aa->len; ++i) {
                        if (!s1_scalar_eq(s1_arr_at(aa, i), s1_arr_at(ab, i))) { res = 0; goto done; }
                    }
                    continue;
                }
                if (erc_a != erc_b) {
                    for (int64_t i = 0; i < aa->len; ++i) {
                        int64_t ea = s1_arr_at(aa, i), eb = s1_arr_at(ab, i);
                        int ok = erc_a ? s1_val_eq_scalar_vs_rc(eb, ea) : s1_val_eq_scalar_vs_rc(ea, eb);
                        if (!ok) { res = 0; goto done; }
                    }
                    continue;
                }
                S1ValFrame *f = s1_vf_push(&stk, &sp, &cap, inl_stk);
                f->kind = S1_VF_ARR;
                f->flag = 1u;
                f->idx = 0u;
                f->lim = (size_t)aa->len;
                f->mask = 0u;
                f->pa = aa;
                f->pb = ab;
                f->walk = NULL;
                continue;
            }
            if (ka == S1_KIND_MAP_NODE) {
                const S1MapNode *ma = (const S1MapNode *)(uintptr_t)ca;
                const S1MapNode *mb = (const S1MapNode *)(uintptr_t)cb;
                if (s1_m_sz(ma) != s1_m_sz(mb)) { res = 0; goto done; }
                if (s1_m_sz(ma) == 0) continue;
                S1MapWalk *w;
                if (!inl_walk_used) {
                    w = &inl_walk;
                    inl_walk_used = 1;
                    s1_map_walk_init(w, ma, mb, 0u);
                } else {
                    w = (S1MapWalk *)malloc(sizeof(S1MapWalk));
                    if (w == NULL) s1_oom_abort("s1_val_eq");
                    s1_map_walk_init(w, ma, mb, 1u);
                }
                S1ValFrame *f = s1_vf_push(&stk, &sp, &cap, inl_stk);
                f->kind = S1_VF_MAP;
                f->flag = 0u;
                f->idx = 0u;
                f->lim = 0u;
                f->mask = 0u;
                f->pa = NULL;
                f->pb = NULL;
                f->walk = w;
                continue;
            }
            if (ka == S1_KIND_PAIR) {
                const int64_t *pa = (const int64_t *)(uintptr_t)ca;
                const int64_t *pb = (const int64_t *)(uintptr_t)cb;
                uint32_t aux_a = s1_hdr_aux(ha), aux_b = s1_hdr_aux(hb);
                int w0_rc_a = (aux_a == S1_PAIR_W0_RC || aux_a == S1_PAIR_BOTH_RC);
                int w0_rc_b = (aux_b == S1_PAIR_W0_RC || aux_b == S1_PAIR_BOTH_RC);
                int w1_rc_a = s1_pair_w1_is_rc(ha, pa);
                int w1_rc_b = s1_pair_w1_is_rc(hb, pb);
                if (w0_rc_a != w0_rc_b) {
                    if (w1_rc_a && pa[1] != 0 && s1_pair_is_untagged_box(ha, pa)
                        && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)pa[1])) == S1_KIND_PAIR) {
                        ca = pa[1]; ca_rc = 1; have_pair = 1; continue;
                    }
                    if (w1_rc_b && pb[1] != 0 && s1_pair_is_untagged_box(hb, pb)
                        && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)pb[1])) == S1_KIND_PAIR) {
                        cb = pb[1]; cb_rc = 1; have_pair = 1; continue;
                    }
                }
                int u_shape = !w0_rc_a && !w0_rc_b
                    && s1_pair_is_tagged_union_shape(ha) && s1_pair_is_tagged_union_shape(hb);
                if (u_shape && !w1_rc_a && !w1_rc_b) {
                    if (pa[0] == S1_TAG_NA_F64 && pb[0] == S1_TAG_NA_F64) {
                        if (!s1_f64_bits_eq(pa[1], pb[1])) { res = 0; goto done; }
                        continue;
                    }
                    if ((pa[0] == 0 && s1_tag_is_na_scalar(pb[0]))
                        || (pb[0] == 0 && s1_tag_is_na_scalar(pa[0]))) {
                        int is_f = (pa[0] == S1_TAG_NA_F64 || pb[0] == S1_TAG_NA_F64);
                        int ok = is_f ? s1_f64_bits_eq(pa[1], pb[1]) : s1_scalar_eq(pa[1], pb[1]);
                        if (!ok) { res = 0; goto done; }
                        continue;
                    }
                }
                if (u_shape && w1_rc_a && w1_rc_b && pa[0] != pb[0] && pa[1] != 0 && pb[1] != 0) {
                    if (pa[0] == 0 && s1_tag_matches_rc_obj(pb[0], s1_chdr((const void *)(uintptr_t)pa[1]))) {
                        ca = pa[1]; cb = pb[1]; ca_rc = 1; cb_rc = 1; have_pair = 1; continue;
                    }
                    if (pb[0] == 0 && s1_tag_matches_rc_obj(pa[0], s1_chdr((const void *)(uintptr_t)pb[1]))) {
                        ca = pa[1]; cb = pb[1]; ca_rc = 1; cb_rc = 1; have_pair = 1; continue;
                    }
                }
                if (w0_rc_a != w0_rc_b || pa[0] != pb[0]) {
                    if (!w0_rc_a && !w0_rc_b) {
                        if (!s1_scalar_eq(pa[0], pb[0])) {
                            if (w1_rc_a && pa[1] != 0 && s1_pair_is_untagged_box(ha, pa)
                                && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)pa[1])) == S1_KIND_PAIR) {
                                ca = pa[1]; ca_rc = 1; have_pair = 1; continue;
                            }
                            if (w1_rc_b && pb[1] != 0 && s1_pair_is_untagged_box(hb, pb)
                                && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)pb[1])) == S1_KIND_PAIR) {
                                cb = pb[1]; cb_rc = 1; have_pair = 1; continue;
                            }
                            res = 0; goto done;
                        }
                    } else if (w0_rc_a && w0_rc_b) {
                        S1ValFrame *f = s1_vf_push(&stk, &sp, &cap, inl_stk);
                        f->kind = S1_VF_PAIR_W1;
                        f->flag = (uint8_t)(w1_rc_a | (w1_rc_b << 1));
                        f->idx = 0u;
                        f->lim = 0u;
                        f->mask = 0u;
                        f->pa = pa;
                        f->pb = pb;
                        f->walk = NULL;
                        ca = pa[0];
                        cb = pb[0];
                        ca_rc = 1;
                        cb_rc = 1;
                        have_pair = 1;
                        continue;
                    } else {
                        int ok0 = w0_rc_a ? s1_val_eq_scalar_vs_rc(pb[0], pa[0])
                                          : s1_val_eq_scalar_vs_rc(pa[0], pb[0]);
                        if (!ok0) { res = 0; goto done; }
                    }
                }
                if (pa[1] == 0 && pb[1] == 0) continue;
                if (w1_rc_a != w1_rc_b || pa[1] != pb[1]) {
                    if (!w1_rc_a && !w1_rc_b) {
                        if (!s1_scalar_eq(pa[1], pb[1])) { res = 0; goto done; }
                    } else if (w1_rc_a && w1_rc_b) {
                        ca = pa[1];
                        cb = pb[1];
                        ca_rc = 1;
                        cb_rc = 1;
                        have_pair = 1;
                        continue;
                    } else {
                        if (w1_rc_a && pa[1] != 0 && s1_pair_is_untagged_box(ha, pa)
                            && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)pa[1])) == S1_KIND_PAIR) {
                            ca = pa[1]; ca_rc = 1; have_pair = 1; continue;
                        }
                        if (w1_rc_b && pb[1] != 0 && s1_pair_is_untagged_box(hb, pb)
                            && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)pb[1])) == S1_KIND_PAIR) {
                            cb = pb[1]; cb_rc = 1; have_pair = 1; continue;
                        }
                        int ok1 = w1_rc_a ? s1_val_eq_scalar_vs_rc(pb[1], pa[1])
                                          : s1_val_eq_scalar_vs_rc(pa[1], pb[1]);
                        if (!ok1) { res = 0; goto done; }
                    }
                } else if (w1_rc_a && w1_rc_b && s1_rc_pair_is_f64_nan(pa[1])) {
                    res = 0; goto done;
                }
                continue;
            }
            if (ka == S1_KIND_BOX) {
                uint32_t nw = s1_hdr_aux(ha);
                if (nw != s1_hdr_aux(hb)) { res = 0; goto done; }
                uint64_t mask_a = s1_hdr_hi48(ha), mask_b = s1_hdr_hi48(hb);
                const int64_t *pa = (const int64_t *)(uintptr_t)ca;
                const int64_t *pb = (const int64_t *)(uintptr_t)cb;
                if (mask_a == 0u && mask_b == 0u) {
                    for (uint32_t i = 0u; i < nw; ++i) {
                        if (!s1_scalar_eq(pa[i], pb[i])) { res = 0; goto done; }
                    }
                    continue;
                }
                S1ValFrame *f = s1_vf_push(&stk, &sp, &cap, inl_stk);
                f->kind = S1_VF_BOX;
                f->flag = 0u;
                f->idx = 0u;
                f->lim = (size_t)nw;
                f->mask = mask_a;
                f->pa = pa;
                f->pb = pb;
                f->walk = NULL;
                continue;
            }
            if (ka == S1_KIND_BOX_BIG) {
                size_t nw = (size_t)s1_hdr_hi48(ha);
                if (nw != (size_t)s1_hdr_hi48(hb)) { res = 0; goto done; }
                S1ValFrame *f = s1_vf_push(&stk, &sp, &cap, inl_stk);
                f->kind = S1_VF_BOX_BIG;
                f->flag = 0u;
                f->idx = 0u;
                f->lim = nw;
                f->mask = 0u;
                f->pa = (const int64_t *)(uintptr_t)ca;
                f->pb = (const int64_t *)(uintptr_t)cb;
                f->walk = NULL;
                continue;
            }
            res = 0;
            goto done;
        }
        if (sp == 0u) break;
        S1ValFrame *f = &stk[sp - 1u];
        if (f->kind == S1_VF_PAIR_W1) {
            const int64_t *pa = (const int64_t *)f->pa;
            const int64_t *pb = (const int64_t *)f->pb;
            uint8_t w1_fl = f->flag;
            sp -= 1u;
            if (pa[1] == 0 && pb[1] == 0) continue;
            if (w1_fl == 0u) {
                if (pa[1] != pb[1] && !s1_scalar_eq(pa[1], pb[1])) { res = 0; goto done; }
            } else if (w1_fl == 3u) {
                if (pa[1] == pb[1]) {
                    if (s1_rc_pair_is_f64_nan(pa[1])) { res = 0; goto done; }
                } else {
                    ca = pa[1];
                    cb = pb[1];
                    ca_rc = 1;
                    cb_rc = 1;
                    have_pair = 1;
                }
            } else {
                int ok1 = (w1_fl == 1u) ? s1_val_eq_scalar_vs_rc(pb[1], pa[1])
                                        : s1_val_eq_scalar_vs_rc(pa[1], pb[1]);
                if (!ok1) { res = 0; goto done; }
            }
            continue;
        }
        if (f->kind == S1_VF_ARR) {
            const S1Arr *aa = (const S1Arr *)f->pa;
            const S1Arr *ab = (const S1Arr *)f->pb;
            while (f->idx < f->lim) {
                int64_t ea = s1_arr_at(aa, (int64_t)f->idx);
                int64_t eb = s1_arr_at(ab, (int64_t)f->idx);
                f->idx += 1u;
                if (ea == eb) {
                    if (s1_rc_pair_is_f64_nan(ea)) { res = 0; goto done; }
                    continue;
                }
                ca = ea;
                cb = eb;
                ca_rc = 1;
                cb_rc = 1;
                have_pair = 1;
                break;
            }
            if (!have_pair) sp -= 1u;
            continue;
        }
        if (f->kind == S1_VF_BOX) {
            const int64_t *pa = (const int64_t *)f->pa;
            const int64_t *pb = (const int64_t *)f->pb;
            uint64_t mask_a = f->mask;
            uint64_t mask_b = s1_hdr_hi48(s1_chdr(pb));
            while (f->idx < f->lim) {
                size_t i = f->idx++;
                int ra = i < 48u && (((mask_a >> i) & 1u) != 0u);
                int rb = i < 48u && (((mask_b >> i) & 1u) != 0u);
                if (ra && rb) {
                    if (pa[i] == pb[i]) {
                        if (s1_rc_pair_is_f64_nan(pa[i])) { res = 0; goto done; }
                        continue;
                    }
                    ca = pa[i];
                    cb = pb[i];
                    ca_rc = 1;
                    cb_rc = 1;
                    have_pair = 1;
                    break;
                }
                if (!ra && !rb) {
                    if (pa[i] != pb[i] && !s1_scalar_eq(pa[i], pb[i])) { res = 0; goto done; }
                } else {
                    int ok = ra ? s1_val_eq_scalar_vs_rc(pb[i], pa[i])
                                : s1_val_eq_scalar_vs_rc(pa[i], pb[i]);
                    if (!ok) { res = 0; goto done; }
                }
            }
            if (!have_pair) sp -= 1u;
            continue;
        }
        if (f->kind == S1_VF_BOX_BIG) {
            const int64_t *pa = (const int64_t *)f->pa;
            const int64_t *pb = (const int64_t *)f->pb;
            size_t nw = f->lim;
            const uint64_t *bma = (const uint64_t *)(pa + nw);
            const uint64_t *bmb = (const uint64_t *)(pb + nw);
            while (f->idx < nw) {
                size_t i = f->idx++;
                uint64_t bit_m = 1ULL << (i & 63u);
                int ra = (bma[i >> 6] & bit_m) != 0ULL;
                int rb = (bmb[i >> 6] & bit_m) != 0ULL;
                if (ra && rb) {
                    if (pa[i] == pb[i]) {
                        if (s1_rc_pair_is_f64_nan(pa[i])) { res = 0; goto done; }
                        continue;
                    }
                    ca = pa[i];
                    cb = pb[i];
                    ca_rc = 1;
                    cb_rc = 1;
                    have_pair = 1;
                    break;
                }
                if (!ra && !rb) {
                    if (pa[i] != pb[i] && !s1_scalar_eq(pa[i], pb[i])) { res = 0; goto done; }
                } else {
                    int ok = ra ? s1_val_eq_scalar_vs_rc(pb[i], pa[i])
                                : s1_val_eq_scalar_vs_rc(pa[i], pb[i]);
                    if (!ok) { res = 0; goto done; }
                }
            }
            if (!have_pair) sp -= 1u;
            continue;
        }
        if (f->kind == S1_VF_MAP) {
            S1MapWalk *w = f->walk;
            for (;;) {
                if (w->phase == 1u) {
                    w->phase = 0u;
                    int64_t va = w->pending_va, vb = w->pending_vb;
                    if (w->vrc == 3u) {
                        if (va == vb) {
                            if (s1_rc_pair_is_f64_nan(va)) { res = 0; goto done; }
                        } else {
                            ca = va;
                            cb = vb;
                            ca_rc = 1;
                            cb_rc = 1;
                            have_pair = 1;
                            break;
                        }
                    } else if (w->vrc == 0u) {
                        if (va != vb && !s1_scalar_eq(va, vb)) { res = 0; goto done; }
                    } else {
                        int ok = (w->vrc == 1u) ? s1_val_eq_scalar_vs_rc(vb, va)
                                                : s1_val_eq_scalar_vs_rc(va, vb);
                        if (!ok) { res = 0; goto done; }
                    }
                }
                while (w->ca != NULL) {
                    s1_map_walk_push(&w->stka, &w->ta, &w->capa, w->inline_a, w->ca);
                    w->ca = w->ca->left;
                }
                while (w->cb != NULL) {
                    s1_map_walk_push(&w->stkb, &w->tb, &w->capb, w->inline_b, w->cb);
                    w->cb = w->cb->left;
                }
                if (w->ta == 0u && w->tb == 0u) {
                    if (!w->heap_self) inl_walk_used = 0;
                    s1_map_walk_free(w);
                    sp -= 1u;
                    break;
                }
                if (w->ta == 0u || w->tb == 0u) { res = 0; goto done; }
                const S1MapNode *na = w->stka[--w->ta];
                const S1MapNode *nb = w->stkb[--w->tb];
                w->ca = na->right;
                w->cb = nb->right;
                w->pending_va = na->val;
                w->pending_vb = nb->val;
                w->phase = 1u;
                if (w->krc == 3u) {
                    if (na->key == nb->key) {
                        if (s1_rc_pair_is_f64_nan(na->key)) { res = 0; goto done; }
                    } else {
                        ca = na->key;
                        cb = nb->key;
                        ca_rc = 1;
                        cb_rc = 1;
                        have_pair = 1;
                        break;
                    }
                } else if (w->krc == 0u) {
                    if (na->key != nb->key && !s1_scalar_eq(na->key, nb->key)) { res = 0; goto done; }
                } else {
                    int ok = (w->krc == 1u) ? s1_val_eq_scalar_vs_rc(nb->key, na->key)
                                            : s1_val_eq_scalar_vs_rc(na->key, nb->key);
                    if (!ok) { res = 0; goto done; }
                }
            }
            continue;
        }
    }
done:
    for (size_t i = 0u; i < sp; ++i) {
        if (stk[i].kind == S1_VF_MAP && stk[i].walk != NULL) {
            s1_map_walk_free(stk[i].walk);
        }
    }
    if (stk != inl_stk) free(stk);
    return res;
}

int64_t s1_val_eq(int64_t a, int64_t b) {
    return s1_val_eq_rc(a, b, -1, -1);
}

int64_t s1_tagged_eq_rc(int64_t tl, int64_t pl, int64_t tr, int64_t pr, int64_t rc_enc) {
    if (tl != tr) return 0;
    uint32_t mode = (uint32_t)(rc_enc & 0xFu);
    int is_rc = 0;
    if (mode == S1_PAIR_W1_RC) is_rc = 1;
    else if (mode == S1_PAIR_TAG_ZERO) is_rc = (tl == 0);
    else if (mode == S1_PAIR_TAG_NZ) is_rc = (tl != 0);
    else if (mode == S1_PAIR_TAG_EQ) is_rc = (tl == (int64_t)((uint64_t)rc_enc >> 4));
    if (!is_rc) {
        if (tl == S1_TAG_NA_F64) return s1_f64_bits_eq(pl, pr) ? 1 : 0;
        return (pl == pr || s1_scalar_eq(pl, pr)) ? 1 : 0;
    }
    if (pl == pr) return s1_rc_pair_is_f64_nan(pl) ? 0 : 1;
    if (pl == 0 || pr == 0) return 0;
    return s1_val_eq_rc(pl, pr, 1, 1);
}

int64_t s1_tagged_eq_taglist(
    int64_t tl, int64_t pl, int64_t tr, int64_t pr, int64_t list_ptr, int64_t is_neg
) {
    if (tl != tr) return 0;
    int hit = s1_tag_in_list(tl, (uint64_t)(uintptr_t)list_ptr);
    int is_rc = is_neg ? !hit : hit;
    if (!is_rc) {
        if (tl == S1_TAG_NA_F64) return s1_f64_bits_eq(pl, pr) ? 1 : 0;
        return (pl == pr || s1_scalar_eq(pl, pr)) ? 1 : 0;
    }
    if (pl == pr) return s1_rc_pair_is_f64_nan(pl) ? 0 : 1;
    if (pl == 0 || pr == 0) return 0;
    return s1_val_eq_rc(pl, pr, 1, 1);
}

typedef struct S1DescEqFrame {
    uint8_t kind; /* 1=ARR, 2=BOX, 3=MAP */
    uint8_t flag; /* ARR: erc_a | (erc_b << 1) */
    int64_t child_id;
    size_t idx;
    size_t lim;
    const void *pa;
    const void *pb;
    const S1RcHdr *ha;
    const S1RcHdr *hb;
    const int64_t *node;
    S1MapWalk *walk;
} S1DescEqFrame;

static S1DescEqFrame *s1_df_push(
    S1DescEqFrame **stk, size_t *sp, size_t *cap, S1DescEqFrame *inl
) {
    if (*sp == *cap) {
        if (*cap > SIZE_MAX / 2u || *cap * 2u > SIZE_MAX / sizeof(S1DescEqFrame)) {
            s1_oom_abort("s1_val_eq_desc");
        }
        size_t ncap = *cap * 2u;
        S1DescEqFrame *ns;
        if (*stk == inl) {
            ns = (S1DescEqFrame *)malloc(ncap * sizeof(S1DescEqFrame));
            if (ns == NULL) s1_oom_abort("s1_val_eq_desc");
            memcpy(ns, inl, *sp * sizeof(S1DescEqFrame));
        } else {
            ns = (S1DescEqFrame *)realloc(*stk, ncap * sizeof(S1DescEqFrame));
            if (ns == NULL) s1_oom_abort("s1_val_eq_desc");
        }
        *stk = ns;
        *cap = ncap;
    }
    return &(*stk)[(*sp)++];
}

static inline int s1_desc_box_slot_rc(
    uint32_t bkind, const S1RcHdr *h, const int64_t *p, size_t lim, size_t i
) {
    if (bkind == S1_KIND_PAIR) {
        uint32_t aux = s1_hdr_aux(h);
        return (i == 0u) ? (aux == S1_PAIR_W0_RC || aux == S1_PAIR_BOTH_RC) : s1_pair_w1_is_rc(h, p);
    }
    if (bkind == S1_KIND_BOX) {
        return i < 48u && (((s1_hdr_hi48(h) >> i) & 1ULL) != 0ULL);
    }
    const uint64_t *bm = (const uint64_t *)(p + lim);
    return ((bm[i >> 6] >> (i & 63u)) & 1ULL) != 0ULL;
}

static int s1_val_eq_desc_id_rc(
    int64_t a, int64_t b, const int64_t *desc, int64_t root_id, int init_a_rc, int init_b_rc
) {
    if (desc == NULL) {
        if (init_a_rc == 0 && init_b_rc == 0) return s1_scalar_eq(a, b) != 0 ? 1 : 0;
        if (init_a_rc == 0 && init_b_rc == 1) return s1_val_eq_scalar_vs_rc(a, b) != 0 ? 1 : 0;
        if (init_a_rc == 1 && init_b_rc == 0) return s1_val_eq_scalar_vs_rc(b, a) != 0 ? 1 : 0;
        return s1_val_eq_rc(a, b, init_a_rc, init_b_rc) != 0 ? 1 : 0;
    }
    int64_t n_nodes = desc[0];
    S1DescEqFrame inl_stk[64];
    S1DescEqFrame *stk = inl_stk;
    size_t sp = 0u, cap = 64u;
    S1MapWalk inl_walk;
    int inl_walk_used = 0;
    int64_t ca = a, cb = b, cid = root_id;
    int ca_rc = init_a_rc, cb_rc = init_b_rc;
    int have_pair = 1;
    int res = 1;

    for (;;) {
        if (have_pair) {
            have_pair = 0;
            if (cid == 1) {
                if (ca_rc == 0 && cb_rc == 1) {
                    if (!s1_val_eq_scalar_vs_rc_mode(ca, cb, 1)) { res = 0; goto done; }
                } else if (ca_rc == 1 && cb_rc == 0) {
                    if (!s1_val_eq_scalar_vs_rc_mode(cb, ca, 1)) { res = 0; goto done; }
                } else if (ca_rc == 1 && cb_rc == 1) {
                    if (!s1_box_eq_fmask_rc(ca, cb, 2ULL, 1, 1)) { res = 0; goto done; }
                } else {
                    if (!s1_f64_bits_eq(ca, cb)) { res = 0; goto done; }
                }
                continue;
            }
            if (cid == -2) {
                if (ca_rc == 0 && cb_rc == 1) {
                    if (!s1_val_eq_scalar_vs_rc(ca, cb)) { res = 0; goto done; }
                } else if (ca_rc == 1 && cb_rc == 0) {
                    if (!s1_val_eq_scalar_vs_rc(cb, ca)) { res = 0; goto done; }
                } else {
                    if (!s1_scalar_eq(ca, cb)) { res = 0; goto done; }
                }
                continue;
            }
            if (cid == -1) {
                if (ca_rc == 0 && cb_rc == 0) {
                    if (!s1_scalar_eq(ca, cb)) { res = 0; goto done; }
                } else if (ca_rc == 0 && cb_rc == 1) {
                    if (!s1_val_eq_scalar_vs_rc(ca, cb)) { res = 0; goto done; }
                } else if (ca_rc == 1 && cb_rc == 0) {
                    if (!s1_val_eq_scalar_vs_rc(cb, ca)) { res = 0; goto done; }
                } else if (ca == cb) {
                    if (ca_rc == 1 && s1_rc_pair_is_f64_nan(ca)) { res = 0; goto done; }
                } else if (!s1_val_eq_rc(ca, cb, ca_rc, cb_rc)) { res = 0; goto done; }
                continue;
            }
            if (cid == 0) {
                if (ca_rc == 1 && cb_rc == 1) {
                    if (ca == cb ? s1_rc_pair_is_f64_nan(ca) : !s1_val_eq_rc(ca, cb, 1, 1)) { res = 0; goto done; }
                } else if (ca_rc == 0 && cb_rc == 1) {
                    if (!s1_val_eq_scalar_vs_rc(ca, cb)) { res = 0; goto done; }
                } else if (ca_rc == 1 && cb_rc == 0) {
                    if (!s1_val_eq_scalar_vs_rc(cb, ca)) { res = 0; goto done; }
                } else {
                    if (!s1_scalar_eq(ca, cb)) { res = 0; goto done; }
                }
                continue;
            }
            int64_t nidx = cid - 2;
            if (nidx < 0 || nidx >= n_nodes) {
                if (ca_rc == 0 && cb_rc == 0) {
                    if (!s1_scalar_eq(ca, cb)) { res = 0; goto done; }
                } else if (ca_rc == 0 && cb_rc == 1) {
                    if (!s1_val_eq_scalar_vs_rc(ca, cb)) { res = 0; goto done; }
                } else if (ca_rc == 1 && cb_rc == 0) {
                    if (!s1_val_eq_scalar_vs_rc(cb, ca)) { res = 0; goto done; }
                } else if (ca != cb && !s1_val_eq_rc(ca, cb, ca_rc, cb_rc)) { res = 0; goto done; }
                continue;
            }
            int64_t off = desc[1 + nidx];
            int64_t nkind = desc[off];
            if (nkind == 1) {
                if (ca_rc == 0 || cb_rc == 0) {
                    if (ca_rc == 0 && cb_rc == 0) {
                        if (!s1_scalar_eq(ca, cb)) { res = 0; goto done; }
                    } else {
                        int ok = ca_rc ? s1_val_eq_scalar_vs_rc(cb, ca) : s1_val_eq_scalar_vs_rc(ca, cb);
                        if (!ok) { res = 0; goto done; }
                    }
                    continue;
                }
                const S1Arr *aa = ca != 0 ? (const S1Arr *)(uintptr_t)ca : g_empty_arr_ptr;
                const S1Arr *ab = cb != 0 ? (const S1Arr *)(uintptr_t)cb : g_empty_arr_ptr;
                if (aa->len != ab->len) { res = 0; goto done; }
                if (aa->len == 0) continue;
                if (s1_arr_is_packed_f32(aa) || s1_arr_is_packed_f32(ab)) {
                    if (!s1_arr_f32_eq_raw(aa, ab)) { res = 0; goto done; }
                    continue;
                }
                if (s1_arr_is_unboxed(aa) || s1_arr_is_unboxed(ab)) {
                    if (!s1_arr_unboxed_eq_desc_id(aa, ab, desc, desc[off + 1])) { res = 0; goto done; }
                    continue;
                }
                S1DescEqFrame *f = s1_df_push(&stk, &sp, &cap, inl_stk);
                f->kind = 1u;
                f->flag = (uint8_t)(s1_arr_elem_rc(aa) | (s1_arr_elem_rc(ab) << 1));
                f->child_id = desc[off + 1];
                f->idx = 0u;
                f->lim = (size_t)aa->len;
                f->pa = aa;
                f->pb = ab;
                f->ha = NULL;
                f->hb = NULL;
                f->node = NULL;
                f->walk = NULL;
                continue;
            }
            if (nkind == 2) {
                if (ca_rc == 0 || cb_rc == 0) {
                    if (ca_rc == 0 && cb_rc == 0) {
                        if (!s1_scalar_eq(ca, cb)) { res = 0; goto done; }
                    } else {
                        int ok = ca_rc ? s1_val_eq_scalar_vs_rc(cb, ca) : s1_val_eq_scalar_vs_rc(ca, cb);
                        if (!ok) { res = 0; goto done; }
                    }
                    continue;
                }
                if (ca == 0 && cb == 0) continue;
                if (ca == 0 || cb == 0) { res = 0; goto done; }
                const S1MapNode *ma = (const S1MapNode *)(uintptr_t)ca;
                const S1MapNode *mb = (const S1MapNode *)(uintptr_t)cb;
                if (s1_m_sz(ma) != s1_m_sz(mb)) { res = 0; goto done; }
                if (s1_m_sz(ma) == 0) continue;
                S1MapWalk *w;
                if (!inl_walk_used) {
                    w = &inl_walk;
                    inl_walk_used = 1;
                    s1_map_walk_init(w, ma, mb, 0u);
                } else {
                    w = (S1MapWalk *)malloc(sizeof(S1MapWalk));
                    if (w == NULL) s1_oom_abort("s1_val_eq_desc");
                    s1_map_walk_init(w, ma, mb, 1u);
                }
                S1DescEqFrame *f = s1_df_push(&stk, &sp, &cap, inl_stk);
                f->kind = 3u;
                f->flag = 0u;
                f->child_id = desc[off + 1];
                f->idx = 0u;
                f->lim = 0u;
                f->pa = NULL;
                f->pb = NULL;
                f->ha = NULL;
                f->hb = NULL;
                f->node = NULL;
                f->walk = w;
                continue;
            }
            if (nkind == 3) {
                if (ca_rc == 0 || cb_rc == 0) {
                    if (ca_rc == 0 && cb_rc == 0) {
                        if (!s1_scalar_eq(ca, cb)) { res = 0; goto done; }
                    } else {
                        int ok = ca_rc ? s1_val_eq_scalar_vs_rc(cb, ca)
                                       : s1_val_eq_scalar_vs_rc(ca, cb);
                        if (!ok) { res = 0; goto done; }
                    }
                    continue;
                }
                if (ca == 0 || cb == 0) {
                    if (ca != cb) { res = 0; goto done; }
                    continue;
                }
                if ((ca_rc < 0 && !s1_is_live_rt_obj(ca)) || (cb_rc < 0 && !s1_is_live_rt_obj(cb))) {
                    if (!s1_scalar_eq(ca, cb)) { res = 0; goto done; }
                    continue;
                }
                const S1RcHdr *ha = s1_chdr((const void *)(uintptr_t)ca);
                const S1RcHdr *hb = s1_chdr((const void *)(uintptr_t)cb);
                uint32_t ka = s1_hdr_kind(ha), kb = s1_hdr_kind(hb);
                if (ka != kb) {
                    if (ka == S1_KIND_PAIR) {
                        const int64_t *pa0 = (const int64_t *)(uintptr_t)ca;
                        if (s1_pair_is_tagged_union_shape(ha) && s1_pair_w1_is_rc(ha, pa0)
                            && s1_tag_matches_rc_obj(pa0[0], hb)) {
                            ca = pa0[1]; ca_rc = 1; have_pair = 1; continue;
                        }
                    }
                    if (kb == S1_KIND_PAIR) {
                        const int64_t *pb0 = (const int64_t *)(uintptr_t)cb;
                        if (s1_pair_is_tagged_union_shape(hb) && s1_pair_w1_is_rc(hb, pb0)
                            && s1_tag_matches_rc_obj(pb0[0], ha)) {
                            cb = pb0[1]; cb_rc = 1; have_pair = 1; continue;
                        }
                    }
                    res = 0; goto done;
                }
                if (ka != S1_KIND_BOX && ka != S1_KIND_BOX_BIG && ka != S1_KIND_PAIR) {
                    if (ca != cb && !s1_val_eq_rc(ca, cb, ca_rc, cb_rc)) { res = 0; goto done; }
                    continue;
                }
                size_t nw = (ka == S1_KIND_PAIR) ? 2u
                          : ((ka == S1_KIND_BOX) ? (size_t)s1_hdr_aux(ha) : (size_t)s1_hdr_hi48(ha));
                size_t nwb = (kb == S1_KIND_PAIR) ? 2u
                           : ((kb == S1_KIND_BOX) ? (size_t)s1_hdr_aux(hb) : (size_t)s1_hdr_hi48(hb));
                if (nw != nwb) { res = 0; goto done; }
                S1DescEqFrame *f = s1_df_push(&stk, &sp, &cap, inl_stk);
                f->kind = 2u;
                f->flag = 0u;
                f->child_id = (int64_t)ka;
                f->idx = 0u;
                f->lim = nw;
                f->pa = (const int64_t *)(uintptr_t)ca;
                f->pb = (const int64_t *)(uintptr_t)cb;
                f->ha = ha;
                f->hb = hb;
                f->node = desc + off + 1;
                f->walk = NULL;
                continue;
            }
            if (nkind == 4) {
                int pa_is = (ca_rc != 0) && ca != 0 && (ca_rc == 1 || s1_is_live_rt_obj(ca))
                    && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)ca)) == S1_KIND_PAIR;
                int pb_is = (cb_rc != 0) && cb != 0 && (cb_rc == 1 || s1_is_live_rt_obj(cb))
                    && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)cb)) == S1_KIND_PAIR;
                const S1RcHdr *ha = pa_is ? s1_chdr((const void *)(uintptr_t)ca) : NULL;
                const S1RcHdr *hb = pb_is ? s1_chdr((const void *)(uintptr_t)cb) : NULL;
                const int64_t *pa = pa_is ? (const int64_t *)(uintptr_t)ca : NULL;
                const int64_t *pb = pb_is ? (const int64_t *)(uintptr_t)cb : NULL;
                int64_t ta = pa_is ? pa[0] : 0;
                int64_t tb = pb_is ? pb[0] : 0;
                int64_t va = pa_is ? pa[1] : ca;
                int64_t vb = pb_is ? pb[1] : cb;
                int w1a = pa_is ? s1_pair_w1_is_rc(ha, pa)
                                : (ca_rc == 0 ? 0 : (ca_rc == 1 ? 1 : (s1_is_live_rt_obj(va) ? 1 : 0)));
                int w1b = pb_is ? s1_pair_w1_is_rc(hb, pb)
                                : (cb_rc == 0 ? 0 : (cb_rc == 1 ? 1 : (s1_is_live_rt_obj(vb) ? 1 : 0)));
                int64_t match_tag = ta;
                if (pa_is != pb_is) {
                    int is_left = pa_is;
                    const S1RcHdr *uh = is_left ? ha : hb;
                    int64_t utag = is_left ? ta : tb;
                    int uw1 = is_left ? w1a : w1b;
                    int64_t uval = is_left ? va : vb;
                    int64_t pval = is_left ? cb : ca;
                    int prc = is_left ? w1b : w1a;
                    if (!s1_pair_is_tagged_union_shape(uh)) { res = 0; goto done; }
                    if (prc == 0) {
                        if (utag == 0 && uw1) {
                            int64_t pid0 = 0;
                            if (s1_desc_find_tag(desc, off, 0, &pid0) && pid0 >= 2) {
                                ca = is_left ? uval : pval;
                                cb = is_left ? pval : uval;
                                ca_rc = is_left ? 1 : 0;
                                cb_rc = is_left ? 0 : 1;
                                cid = pid0;
                                have_pair = 1;
                                continue;
                            }
                            if (!s1_val_eq_scalar_vs_rc(pval, uval)) { res = 0; goto done; }
                            continue;
                        }
                        if (uw1 || (utag != 0 && !s1_tag_is_na_scalar(utag))) { res = 0; goto done; }
                        match_tag = utag;
                    } else {
                        if (!uw1 || uval == 0 || pval == 0) {
                            if (uval != pval || !uw1) { res = 0; goto done; }
                            if (utag != 0 && utag != S1_TAG_NA_MAP && utag != S1_TAG_NA_SET
                                && utag != S1_TAG_NA_ZSET) { res = 0; goto done; }
                            continue;
                        }
                        if (!s1_tag_matches_rc_obj(utag, s1_chdr((const void *)(uintptr_t)pval))) {
                            res = 0; goto done;
                        }
                        match_tag = utag;
                    }
                } else if (ta != tb) {
                    int cross_ok = pa_is && pb_is
                        && s1_pair_is_tagged_union_shape(ha) && s1_pair_is_tagged_union_shape(hb);
                    if (cross_ok && !w1a && !w1b
                        && ((ta == 0 && s1_tag_is_na_scalar(tb))
                            || (tb == 0 && s1_tag_is_na_scalar(ta)))) {
                        match_tag = ta != 0 ? ta : tb;
                    } else if (cross_ok && w1a && w1b && va != 0 && vb != 0
                        && ((ta == 0 && s1_tag_matches_rc_obj(tb, s1_chdr((const void *)(uintptr_t)va)))
                            || (tb == 0 && s1_tag_matches_rc_obj(ta, s1_chdr((const void *)(uintptr_t)vb))))) {
                        match_tag = ta != 0 ? ta : tb;
                    } else {
                        res = 0; goto done;
                    }
                }
                if (pa_is && pb_is && ta == tb && va == 0 && vb == 0) continue;
                int64_t pid = 0;
                if (s1_desc_find_tag(desc, off, match_tag, &pid)) {
                    ca = va;
                    cb = vb;
                    ca_rc = w1a;
                    cb_rc = w1b;
                    cid = pid;
                    have_pair = 1;
                    continue;
                }
                if (w1a && w1b) {
                    if (va == vb ? s1_rc_pair_is_f64_nan(va)
                                 : (va == 0 || vb == 0 || !s1_val_eq_rc(va, vb, 1, 1))) {
                        res = 0; goto done;
                    }
                } else if (!w1a && !w1b) {
                    int ok = (match_tag == S1_TAG_NA_F64) ? s1_f64_bits_eq(va, vb) : s1_scalar_eq(va, vb);
                    if (!ok) { res = 0; goto done; }
                } else {
                    int ok = w1a ? s1_val_eq_scalar_vs_rc(vb, va)
                                 : s1_val_eq_scalar_vs_rc(va, vb);
                    if (!ok) { res = 0; goto done; }
                }
                continue;
            }
            if (ca_rc == 0 && cb_rc == 0) {
                if (!s1_scalar_eq(ca, cb)) { res = 0; goto done; }
            } else if (ca_rc == 0 && cb_rc == 1) {
                if (!s1_val_eq_scalar_vs_rc(ca, cb)) { res = 0; goto done; }
            } else if (ca_rc == 1 && cb_rc == 0) {
                if (!s1_val_eq_scalar_vs_rc(cb, ca)) { res = 0; goto done; }
            } else if (ca != cb && !s1_val_eq_rc(ca, cb, ca_rc, cb_rc)) { res = 0; goto done; }
            continue;
        }
        if (sp == 0u) break;
        S1DescEqFrame *f = &stk[sp - 1u];
        if (f->kind == 1u) {
            const S1Arr *aa = (const S1Arr *)f->pa;
            const S1Arr *ab = (const S1Arr *)f->pb;
            uint32_t erc_a = (uint32_t)(f->flag & 1u);
            uint32_t erc_b = (uint32_t)((f->flag >> 1) & 1u);
            while (f->idx < f->lim) {
                int64_t ea = s1_arr_at(aa, (int64_t)f->idx);
                int64_t eb = s1_arr_at(ab, (int64_t)f->idx);
                f->idx += 1u;
                if (f->child_id == 1) {
                    if (!erc_a && !erc_b) { if (!s1_f64_bits_eq(ea, eb)) { res = 0; goto done; } }
                    else if (erc_a && !erc_b) { if (!s1_val_eq_scalar_vs_rc_mode(eb, ea, 1)) { res = 0; goto done; } }
                    else if (!erc_a && erc_b) { if (!s1_val_eq_scalar_vs_rc_mode(ea, eb, 1)) { res = 0; goto done; } }
                    else { if (!s1_box_eq_fmask_rc(ea, eb, 2ULL, 1, 1)) { res = 0; goto done; } }
                } else if (f->child_id == -2) {
                    if (!erc_a && !erc_b) { if (!s1_scalar_eq(ea, eb)) { res = 0; goto done; } }
                    else {
                        int ok = erc_a ? s1_val_eq_scalar_vs_rc(eb, ea) : s1_val_eq_scalar_vs_rc(ea, eb);
                        if (!ok) { res = 0; goto done; }
                    }
                } else if (f->child_id == -1) {
                    if (erc_a && erc_b) {
                        if (ea == eb ? s1_rc_pair_is_f64_nan(ea) : !s1_val_eq_rc(ea, eb, 1, 1)) { res = 0; goto done; }
                    } else if (!erc_a && !erc_b) {
                        if (!s1_scalar_eq(ea, eb)) { res = 0; goto done; }
                    } else {
                        int ok = erc_a ? s1_val_eq_scalar_vs_rc(eb, ea) : s1_val_eq_scalar_vs_rc(ea, eb);
                        if (!ok) { res = 0; goto done; }
                    }
                } else if (f->child_id >= 2) {
                    ca = ea; cb = eb; ca_rc = (int)erc_a; cb_rc = (int)erc_b;
                    cid = f->child_id; have_pair = 1; break;
                } else if (erc_a && erc_b) {
                    if (ea == eb ? s1_rc_pair_is_f64_nan(ea) : !s1_val_eq_rc(ea, eb, 1, 1)) { res = 0; goto done; }
                } else if (!erc_a && !erc_b) {
                    if (!s1_scalar_eq(ea, eb)) { res = 0; goto done; }
                } else {
                    int ok = erc_a ? s1_val_eq_scalar_vs_rc(eb, ea) : s1_val_eq_scalar_vs_rc(ea, eb);
                    if (!ok) { res = 0; goto done; }
                }
            }
            if (!have_pair) sp -= 1u;
            continue;
        }
        if (f->kind == 2u) {
            const int64_t *pa = (const int64_t *)f->pa;
            const int64_t *pb = (const int64_t *)f->pb;
            const S1RcHdr *ha = f->ha;
            const S1RcHdr *hb = f->hb;
            size_t nf = (size_t)f->node[0];
            uint32_t bkind = (uint32_t)f->child_id;
            while (f->idx < f->lim) {
                size_t i = f->idx++;
                int64_t fid = i < nf ? f->node[1u + i] : 0;
                if (fid >= 2) {
                    ca = pa[i]; cb = pb[i];
                    ca_rc = s1_desc_box_slot_rc(bkind, ha, pa, f->lim, i);
                    cb_rc = s1_desc_box_slot_rc(bkind, hb, pb, f->lim, i);
                    cid = fid; have_pair = 1; break;
                }
                int ra = s1_desc_box_slot_rc(bkind, ha, pa, f->lim, i);
                int rb = s1_desc_box_slot_rc(bkind, hb, pb, f->lim, i);
                if (fid == 1) {
                    if (!ra && !rb) { if (!s1_f64_bits_eq(pa[i], pb[i])) { res = 0; goto done; } }
                    else if (ra && !rb) { if (!s1_val_eq_scalar_vs_rc_mode(pb[i], pa[i], 1)) { res = 0; goto done; } }
                    else if (!ra && rb) { if (!s1_val_eq_scalar_vs_rc_mode(pa[i], pb[i], 1)) { res = 0; goto done; } }
                    else { if (!s1_box_eq_fmask_rc(pa[i], pb[i], 2ULL, 1, 1)) { res = 0; goto done; } }
                } else if (fid == -2) {
                    if (!ra && !rb) { if (!s1_scalar_eq(pa[i], pb[i])) { res = 0; goto done; } }
                    else {
                        int ok = ra ? s1_val_eq_scalar_vs_rc(pb[i], pa[i]) : s1_val_eq_scalar_vs_rc(pa[i], pb[i]);
                        if (!ok) { res = 0; goto done; }
                    }
                } else {
                    if (ra && rb) {
                        if (pa[i] == pb[i] ? s1_rc_pair_is_f64_nan(pa[i]) : !s1_val_eq_rc(pa[i], pb[i], 1, 1)) {
                            res = 0; goto done;
                        }
                    } else if (!ra && !rb) {
                        if (pa[i] != pb[i] && !s1_scalar_eq(pa[i], pb[i])) { res = 0; goto done; }
                    } else {
                        int ok = ra ? s1_val_eq_scalar_vs_rc(pb[i], pa[i])
                                    : s1_val_eq_scalar_vs_rc(pa[i], pb[i]);
                        if (!ok) { res = 0; goto done; }
                    }
                }
            }
            if (!have_pair) sp -= 1u;
            continue;
        }
        if (f->kind == 3u) {
            S1MapWalk *w = f->walk;
            for (;;) {
                while (w->ca != NULL) {
                    s1_map_walk_push(&w->stka, &w->ta, &w->capa, w->inline_a, w->ca);
                    w->ca = w->ca->left;
                }
                while (w->cb != NULL) {
                    s1_map_walk_push(&w->stkb, &w->tb, &w->capb, w->inline_b, w->cb);
                    w->cb = w->cb->left;
                }
                if (w->ta == 0u && w->tb == 0u) {
                    if (!w->heap_self) inl_walk_used = 0;
                    s1_map_walk_free(w);
                    sp -= 1u;
                    break;
                }
                if (w->ta == 0u || w->tb == 0u) { res = 0; goto done; }
                const S1MapNode *na = w->stka[--w->ta];
                const S1MapNode *nb = w->stkb[--w->tb];
                w->ca = na->right;
                w->cb = nb->right;
                if (w->krc == 3u) {
                    if (na->key == nb->key ? s1_rc_pair_is_f64_nan(na->key) : !s1_val_eq_rc(na->key, nb->key, 1, 1)) {
                        res = 0; goto done;
                    }
                } else if (w->krc == 0u) {
                    if (na->key != nb->key && !s1_scalar_eq(na->key, nb->key)) { res = 0; goto done; }
                } else {
                    int ok = (w->krc == 1u) ? s1_val_eq_scalar_vs_rc(nb->key, na->key)
                                            : s1_val_eq_scalar_vs_rc(na->key, nb->key);
                    if (!ok) { res = 0; goto done; }
                }
                if (f->child_id >= 2) {
                    ca = na->val; cb = nb->val;
                    ca_rc = (int)(w->vrc & 1u); cb_rc = (int)((w->vrc >> 1) & 1u);
                    cid = f->child_id; have_pair = 1; break;
                }
                if (f->child_id == 1) {
                    if (w->vrc == 0u) { if (!s1_f64_bits_eq(na->val, nb->val)) { res = 0; goto done; } }
                    else if (w->vrc == 1u) { if (!s1_val_eq_scalar_vs_rc_mode(nb->val, na->val, 1)) { res = 0; goto done; } }
                    else if (w->vrc == 2u) { if (!s1_val_eq_scalar_vs_rc_mode(na->val, nb->val, 1)) { res = 0; goto done; } }
                    else { if (!s1_box_eq_fmask_rc(na->val, nb->val, 2ULL, 1, 1)) { res = 0; goto done; } }
                } else if (f->child_id == -2) {
                    if (w->vrc == 0u) { if (!s1_scalar_eq(na->val, nb->val)) { res = 0; goto done; } }
                    else {
                        int ok = (w->vrc == 1u) ? s1_val_eq_scalar_vs_rc(nb->val, na->val)
                                                : s1_val_eq_scalar_vs_rc(na->val, nb->val);
                        if (!ok) { res = 0; goto done; }
                    }
                } else if (w->vrc == 3u) {
                    if (na->val == nb->val ? s1_rc_pair_is_f64_nan(na->val) : !s1_val_eq_rc(na->val, nb->val, 1, 1)) {
                        res = 0; goto done;
                    }
                } else if (w->vrc == 0u) {
                    if (na->val != nb->val && !s1_scalar_eq(na->val, nb->val)) { res = 0; goto done; }
                } else {
                    int ok = (w->vrc == 1u) ? s1_val_eq_scalar_vs_rc(nb->val, na->val)
                                            : s1_val_eq_scalar_vs_rc(na->val, nb->val);
                    if (!ok) { res = 0; goto done; }
                }
            }
            continue;
        }
    }
done:
    for (size_t i = 0u; i < sp; ++i) {
        if (stk[i].kind == 3u && stk[i].walk != NULL) {
            s1_map_walk_free(stk[i].walk);
        }
    }
    if (stk != inl_stk) free(stk);
    return res;
}

static int s1_val_cmp_desc_id_rc(
    int64_t a, int64_t b, const int64_t *desc, int64_t root_id, int init_a_rc, int init_b_rc
) {
    if (desc == NULL) {
        if (init_a_rc == 0 && init_b_rc == 0) return s1_scalar_cmp(a, b);
        if (init_a_rc != init_b_rc && init_a_rc >= 0 && init_b_rc >= 0) return init_a_rc ? 1 : -1;
        return s1_val_cmp_rc(a, b, init_a_rc, init_b_rc);
    }
    int64_t n_nodes = desc[0];
    S1DescEqFrame inl_stk[64];
    S1DescEqFrame *stk = inl_stk;
    size_t sp = 0u, cap = 64u;
    S1MapWalk inl_walk;
    int inl_walk_used = 0;
    int64_t ca = a, cb = b, cid = root_id;
    int ca_rc = init_a_rc, cb_rc = init_b_rc;
    int have_pair = 1;
    int res = 0;

    for (;;) {
        if (have_pair) {
            have_pair = 0;
            if (cid == 1) {
                int c = s1_f64_bits_cmp(ca, cb);
                if (c != 0) { res = c; goto done; }
                continue;
            }
            if (cid == -2) {
                int c = s1_scalar_cmp(ca, cb);
                if (c != 0) { res = c; goto done; }
                continue;
            }
            if (cid == -1) {
                int c = (ca_rc == 0 && cb_rc == 0) ? s1_scalar_cmp(ca, cb)
                      : ((ca_rc != cb_rc && ca_rc >= 0 && cb_rc >= 0) ? (ca_rc ? 1 : -1)
                                                                      : ((ca == cb) ? 0 : s1_val_cmp_rc(ca, cb, ca_rc, cb_rc)));
                if (c != 0) { res = c; goto done; }
                continue;
            }
            if (cid == 0) {
                int c = (ca_rc == 1 && cb_rc == 1) ? ((ca == cb) ? 0 : s1_val_cmp_rc(ca, cb, 1, 1))
                      : ((ca_rc != cb_rc && ca_rc >= 0 && cb_rc >= 0) ? (ca_rc ? 1 : -1)
                                                                      : s1_scalar_cmp(ca, cb));
                if (c != 0) { res = c; goto done; }
                continue;
            }
            int64_t nidx = cid - 2;
            if (nidx < 0 || nidx >= n_nodes) {
                int c = (ca_rc == 0 && cb_rc == 0) ? s1_scalar_cmp(ca, cb)
                      : ((ca_rc != cb_rc && ca_rc >= 0 && cb_rc >= 0) ? (ca_rc ? 1 : -1)
                                                                      : ((ca == cb) ? 0 : s1_val_cmp_rc(ca, cb, ca_rc, cb_rc)));
                if (c != 0) { res = c; goto done; }
                continue;
            }
            int64_t off = desc[1 + nidx];
            int64_t nkind = desc[off];
            if (nkind == 1) {
                if (ca_rc == 0 || cb_rc == 0) {
                    if (ca_rc != cb_rc) { res = ca_rc ? 1 : -1; goto done; }
                    int c = s1_scalar_cmp(ca, cb);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                const S1Arr *aa = ca != 0 ? (const S1Arr *)(uintptr_t)ca : g_empty_arr_ptr;
                const S1Arr *ab = cb != 0 ? (const S1Arr *)(uintptr_t)cb : g_empty_arr_ptr;
                if (s1_arr_is_packed_f32(aa) || s1_arr_is_packed_f32(ab)) {
                    int c = s1_arr_f32_cmp_raw(aa, ab);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                if (s1_arr_is_unboxed(aa) || s1_arr_is_unboxed(ab)) {
                    int c = s1_arr_unboxed_cmp_desc_id(aa, ab, desc, desc[off + 1]);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                int64_t m = aa->len < ab->len ? aa->len : ab->len;
                if (m == 0) {
                    if (aa->len != ab->len) { res = aa->len < ab->len ? -1 : 1; goto done; }
                    continue;
                }
                S1DescEqFrame *f = s1_df_push(&stk, &sp, &cap, inl_stk);
                f->kind = 1u;
                f->flag = (uint8_t)(s1_arr_elem_rc(aa) | (s1_arr_elem_rc(ab) << 1));
                f->child_id = desc[off + 1];
                f->idx = 0u;
                f->lim = (size_t)m;
                f->pa = aa;
                f->pb = ab;
                f->ha = NULL;
                f->hb = NULL;
                f->node = NULL;
                f->walk = NULL;
                continue;
            }
            if (nkind == 2) {
                if (ca_rc == 0 || cb_rc == 0) {
                    if (ca_rc != cb_rc) { res = ca_rc ? 1 : -1; goto done; }
                    int c = s1_scalar_cmp(ca, cb);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                if (ca == 0 && cb == 0) continue;
                if (ca == 0 || cb == 0) { res = ca == 0 ? -1 : 1; goto done; }
                const S1MapNode *ma = (const S1MapNode *)(uintptr_t)ca;
                const S1MapNode *mb = (const S1MapNode *)(uintptr_t)cb;
                S1MapWalk *w;
                if (!inl_walk_used) {
                    w = &inl_walk;
                    inl_walk_used = 1;
                    s1_map_walk_init(w, ma, mb, 0u);
                } else {
                    w = (S1MapWalk *)malloc(sizeof(S1MapWalk));
                    if (w == NULL) s1_oom_abort("s1_val_cmp_desc");
                    s1_map_walk_init(w, ma, mb, 1u);
                }
                S1DescEqFrame *f = s1_df_push(&stk, &sp, &cap, inl_stk);
                f->kind = 3u;
                f->flag = 0u;
                f->child_id = desc[off + 1];
                f->idx = 0u;
                f->lim = 0u;
                f->pa = NULL;
                f->pb = NULL;
                f->ha = NULL;
                f->hb = NULL;
                f->node = NULL;
                f->walk = w;
                continue;
            }
            if (nkind == 3) {
                if (ca_rc == 0 || cb_rc == 0) {
                    if (ca_rc != cb_rc) { res = ca_rc ? 1 : -1; goto done; }
                    int c = s1_scalar_cmp(ca, cb);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                if (ca == cb) continue;
                if (ca == 0 || cb == 0) { res = ca < cb ? -1 : 1; goto done; }
                if ((ca_rc < 0 && !s1_is_live_rt_obj(ca)) || (cb_rc < 0 && !s1_is_live_rt_obj(cb))) {
                    int c = s1_val_cmp_rc(ca, cb, ca_rc, cb_rc);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                const S1RcHdr *ha = s1_chdr((const void *)(uintptr_t)ca);
                const S1RcHdr *hb = s1_chdr((const void *)(uintptr_t)cb);
                uint32_t ka = s1_hdr_kind(ha), kb = s1_hdr_kind(hb);
                if (ka != kb) { res = ka < kb ? -1 : 1; goto done; }
                if (ka != S1_KIND_BOX && ka != S1_KIND_BOX_BIG && ka != S1_KIND_PAIR) {
                    int c = s1_val_cmp_rc(ca, cb, ca_rc, cb_rc);
                    if (c != 0) { res = c; goto done; }
                    continue;
                }
                size_t nw = (ka == S1_KIND_PAIR) ? 2u
                          : ((ka == S1_KIND_BOX) ? (size_t)s1_hdr_aux(ha) : (size_t)s1_hdr_hi48(ha));
                size_t nwb = (kb == S1_KIND_PAIR) ? 2u
                           : ((kb == S1_KIND_BOX) ? (size_t)s1_hdr_aux(hb) : (size_t)s1_hdr_hi48(hb));
                if (nw != nwb) { res = nw < nwb ? -1 : 1; goto done; }
                S1DescEqFrame *f = s1_df_push(&stk, &sp, &cap, inl_stk);
                f->kind = 2u;
                f->flag = 0u;
                f->child_id = (int64_t)ka;
                f->idx = 0u;
                f->lim = nw;
                f->pa = (const int64_t *)(uintptr_t)ca;
                f->pb = (const int64_t *)(uintptr_t)cb;
                f->ha = ha;
                f->hb = hb;
                f->node = desc + off + 1;
                f->walk = NULL;
                continue;
            }
            if (nkind == 4) {
                int pa_is = (ca_rc != 0) && ca != 0 && (ca_rc == 1 || s1_is_live_rt_obj(ca))
                    && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)ca)) == S1_KIND_PAIR;
                int pb_is = (cb_rc != 0) && cb != 0 && (cb_rc == 1 || s1_is_live_rt_obj(cb))
                    && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)cb)) == S1_KIND_PAIR;
                const S1RcHdr *ha = pa_is ? s1_chdr((const void *)(uintptr_t)ca) : NULL;
                const S1RcHdr *hb = pb_is ? s1_chdr((const void *)(uintptr_t)cb) : NULL;
                const int64_t *pa = pa_is ? (const int64_t *)(uintptr_t)ca : NULL;
                const int64_t *pb = pb_is ? (const int64_t *)(uintptr_t)cb : NULL;
                int64_t ta = pa_is ? pa[0] : 0;
                int64_t tb = pb_is ? pb[0] : 0;
                int64_t va = pa_is ? pa[1] : ca;
                int64_t vb = pb_is ? pb[1] : cb;
                int w1a = pa_is ? s1_pair_w1_is_rc(ha, pa)
                                : (ca_rc == 0 ? 0 : (ca_rc == 1 ? 1 : (s1_is_live_rt_obj(va) ? 1 : 0)));
                int w1b = pb_is ? s1_pair_w1_is_rc(hb, pb)
                                : (cb_rc == 0 ? 0 : (cb_rc == 1 ? 1 : (s1_is_live_rt_obj(vb) ? 1 : 0)));
                int64_t match_tag = ta;
                if (pa_is != pb_is) {
                    int is_left = pa_is;
                    const S1RcHdr *uh = is_left ? ha : hb;
                    int64_t utag = is_left ? ta : tb;
                    int uw1 = is_left ? w1a : w1b;
                    int64_t uval = is_left ? va : vb;
                    int64_t pval = is_left ? cb : ca;
                    int prc = is_left ? w1b : w1a;
                    int ok_unwrap = 0;
                    if (s1_pair_is_tagged_union_shape(uh)) {
                        if (prc == 0 && !uw1 && (utag == 0 || s1_tag_is_na_scalar(utag))) {
                            ok_unwrap = 1;
                            match_tag = utag;
                        } else if (prc == 1 && uw1 && uval != 0 && pval != 0
                                   && s1_tag_matches_rc_obj(utag, s1_chdr((const void *)(uintptr_t)pval))) {
                            ok_unwrap = 1;
                            match_tag = utag;
                        }
                    }
                    if (!ok_unwrap) {
                        if (ta != tb) { res = ta < tb ? -1 : 1; goto done; }
                        res = pa_is ? 1 : -1; goto done;
                    }
                } else if (ta != tb) {
                    int cross_ok = pa_is && pb_is
                        && s1_pair_is_tagged_union_shape(ha) && s1_pair_is_tagged_union_shape(hb);
                    if (cross_ok && !w1a && !w1b
                        && ((ta == 0 && s1_tag_is_na_scalar(tb))
                            || (tb == 0 && s1_tag_is_na_scalar(ta)))) {
                        match_tag = ta != 0 ? ta : tb;
                    } else if (cross_ok && w1a && w1b && va != 0 && vb != 0
                        && ((ta == 0 && s1_tag_matches_rc_obj(tb, s1_chdr((const void *)(uintptr_t)va)))
                            || (tb == 0 && s1_tag_matches_rc_obj(ta, s1_chdr((const void *)(uintptr_t)vb))))) {
                        match_tag = ta != 0 ? ta : tb;
                    } else {
                        res = ta < tb ? -1 : 1; goto done;
                    }
                }
                if (pa_is && pb_is && ta == tb && va == 0 && vb == 0) continue;
                int64_t pid = 0;
                if (s1_desc_find_tag(desc, off, match_tag, &pid)) {
                    ca = va;
                    cb = vb;
                    ca_rc = w1a;
                    cb_rc = w1b;
                    cid = pid;
                    have_pair = 1;
                    continue;
                }
                if (va == 0 && vb == 0) continue;
                int ew1a = (va != 0) && w1a;
                int ew1b = (vb != 0) && w1b;
                if (ew1a != ew1b) { res = ew1a ? 1 : -1; goto done; }
                int c = ew1a ? s1_val_cmp_rc(va, vb, 1, 1)
                             : ((match_tag == S1_TAG_NA_F64) ? s1_f64_bits_cmp(va, vb) : s1_scalar_cmp(va, vb));
                if (c != 0) { res = c; goto done; }
                continue;
            }
            {
                int c = (ca_rc == 0 && cb_rc == 0) ? s1_scalar_cmp(ca, cb)
                      : ((ca_rc != cb_rc && ca_rc >= 0 && cb_rc >= 0) ? (ca_rc ? 1 : -1)
                                                                      : ((ca == cb) ? 0 : s1_val_cmp_rc(ca, cb, ca_rc, cb_rc)));
                if (c != 0) { res = c; goto done; }
            }
            continue;
        }
        if (sp == 0u) break;
        S1DescEqFrame *f = &stk[sp - 1u];
        if (f->kind == 1u) {
            const S1Arr *aa = (const S1Arr *)f->pa;
            const S1Arr *ab = (const S1Arr *)f->pb;
            uint32_t erc_a = (uint32_t)(f->flag & 1u);
            uint32_t erc_b = (uint32_t)((f->flag >> 1) & 1u);
            while (f->idx < f->lim) {
                int64_t ea = s1_arr_at(aa, (int64_t)f->idx);
                int64_t eb = s1_arr_at(ab, (int64_t)f->idx);
                f->idx += 1u;
                if (f->child_id == 1) {
                    int c = s1_f64_bits_cmp(ea, eb);
                    if (c != 0) { res = c; goto done; }
                } else if (f->child_id == -2) {
                    int c = s1_scalar_cmp(ea, eb);
                    if (c != 0) { res = c; goto done; }
                } else if (f->child_id == -1) {
                    int c = (ea == eb) ? 0 : s1_val_cmp_rc(ea, eb, (int)erc_a, (int)erc_b);
                    if (c != 0) { res = c; goto done; }
                } else if (f->child_id >= 2) {
                    ca = ea; cb = eb; ca_rc = (int)erc_a; cb_rc = (int)erc_b;
                    cid = f->child_id; have_pair = 1; break;
                } else if (erc_a != erc_b) {
                    res = erc_a ? 1 : -1; goto done;
                } else {
                    int c = erc_a ? ((ea == eb) ? 0 : s1_val_cmp_rc(ea, eb, 1, 1)) : s1_scalar_cmp(ea, eb);
                    if (c != 0) { res = c; goto done; }
                }
            }
            if (!have_pair) {
                sp -= 1u;
                if (aa->len != ab->len) { res = aa->len < ab->len ? -1 : 1; goto done; }
            }
            continue;
        }
        if (f->kind == 2u) {
            const int64_t *pa = (const int64_t *)f->pa;
            const int64_t *pb = (const int64_t *)f->pb;
            const S1RcHdr *ha = f->ha;
            const S1RcHdr *hb = f->hb;
            size_t nf = (size_t)f->node[0];
            uint32_t bkind = (uint32_t)f->child_id;
            while (f->idx < f->lim) {
                size_t i = f->idx++;
                int64_t fid = i < nf ? f->node[1u + i] : 0;
                if (fid == 1) {
                    int c = s1_f64_bits_cmp(pa[i], pb[i]);
                    if (c != 0) { res = c; goto done; }
                } else if (fid == -2) {
                    int c = s1_scalar_cmp(pa[i], pb[i]);
                    if (c != 0) { res = c; goto done; }
                } else if (fid == -1) {
                    int ra_m = s1_desc_box_slot_rc(bkind, ha, pa, f->lim, i);
                    int rb_m = s1_desc_box_slot_rc(bkind, hb, pb, f->lim, i);
                    int c = (pa[i] == pb[i]) ? 0 : s1_val_cmp_rc(pa[i], pb[i], ra_m, rb_m);
                    if (c != 0) { res = c; goto done; }
                } else if (fid >= 2) {
                    ca = pa[i]; cb = pb[i];
                    ca_rc = s1_desc_box_slot_rc(bkind, ha, pa, f->lim, i);
                    cb_rc = s1_desc_box_slot_rc(bkind, hb, pb, f->lim, i);
                    cid = fid; have_pair = 1; break;
                } else {
                    int ra = (pa[i] != 0) && s1_desc_box_slot_rc(bkind, ha, pa, f->lim, i);
                    int rb = (pb[i] != 0) && s1_desc_box_slot_rc(bkind, hb, pb, f->lim, i);
                    if (ra != rb) { res = ra ? 1 : -1; goto done; }
                    if (pa[i] == pb[i]) continue;
                    int c = ra ? s1_val_cmp_rc(pa[i], pb[i], 1, 1) : s1_scalar_cmp(pa[i], pb[i]);
                    if (c != 0) { res = c; goto done; }
                }
            }
            if (!have_pair) sp -= 1u;
            continue;
        }
        if (f->kind == 3u) {
            S1MapWalk *w = f->walk;
            for (;;) {
                while (w->ca != NULL) {
                    s1_map_walk_push(&w->stka, &w->ta, &w->capa, w->inline_a, w->ca);
                    w->ca = w->ca->left;
                }
                while (w->cb != NULL) {
                    s1_map_walk_push(&w->stkb, &w->tb, &w->capb, w->inline_b, w->cb);
                    w->cb = w->cb->left;
                }
                if (w->ta == 0u && w->tb == 0u) {
                    if (!w->heap_self) inl_walk_used = 0;
                    s1_map_walk_free(w);
                    sp -= 1u;
                    break;
                }
                if (w->ta == 0u || w->tb == 0u) { res = w->ta == 0u ? -1 : 1; goto done; }
                const S1MapNode *na = w->stka[--w->ta];
                const S1MapNode *nb = w->stkb[--w->tb];
                w->ca = na->right;
                w->cb = nb->right;
                if (na->key != nb->key) {
                    if (w->krc == 1u) { res = 1; goto done; }
                    if (w->krc == 2u) { res = -1; goto done; }
                    int kc = (w->krc == 3u) ? s1_val_cmp_rc(na->key, nb->key, 1, 1)
                                            : s1_scalar_cmp(na->key, nb->key);
                    if (kc != 0) { res = kc; goto done; }
                }
                if (f->child_id == 1) {
                    int vc = s1_f64_bits_cmp(na->val, nb->val);
                    if (vc != 0) { res = vc; goto done; }
                } else if (f->child_id == -2) {
                    int vc = s1_scalar_cmp(na->val, nb->val);
                    if (vc != 0) { res = vc; goto done; }
                } else if (f->child_id == -1) {
                    int vc = (na->val == nb->val) ? 0
                                                  : s1_val_cmp_rc(na->val, nb->val, (int)(w->vrc & 1u), (int)((w->vrc >> 1) & 1u));
                    if (vc != 0) { res = vc; goto done; }
                } else if (f->child_id >= 2) {
                    ca = na->val; cb = nb->val;
                    ca_rc = (int)(w->vrc & 1u); cb_rc = (int)((w->vrc >> 1) & 1u);
                    cid = f->child_id; have_pair = 1; break;
                } else if (na->val != nb->val) {
                    if (w->vrc == 1u) { res = 1; goto done; }
                    if (w->vrc == 2u) { res = -1; goto done; }
                    int vc = (w->vrc == 3u) ? s1_val_cmp_rc(na->val, nb->val, 1, 1)
                                            : s1_scalar_cmp(na->val, nb->val);
                    if (vc != 0) { res = vc; goto done; }
                }
            }
            continue;
        }
    }
done:
    for (size_t i = 0u; i < sp; ++i) {
        if (stk[i].kind == 3u && stk[i].walk != NULL) {
            s1_map_walk_free(stk[i].walk);
        }
    }
    if (stk != inl_stk) free(stk);
    return res;
}

int64_t s1_tagged_eq_desc(int64_t tl, int64_t pl, int64_t tr, int64_t pr, int64_t desc_ptr) {
    if (tl != tr) return 0;
    const int64_t *desc = (const int64_t *)(uintptr_t)desc_ptr;
    if (desc == NULL || desc[0] <= 0) return s1_scalar_eq(pl, pr) ? 1 : 0;
    int64_t off = desc[1];
    if (desc[off] != 4) return s1_scalar_eq(pl, pr) ? 1 : 0;
    int64_t pid = 0;
    if (s1_desc_find_tag(desc, off, tl, &pid)) {
        if (pid == 1) return s1_f64_bits_eq(pl, pr) ? 1 : 0;
        if (pid == -1) return (pl == pr || (pl != 0 && pr != 0 && s1_val_eq_rc(pl, pr, 1, 1))) ? 1 : 0;
        if (pid >= 2) return s1_val_eq_desc_id_rc(pl, pr, desc, pid, 1, 1) ? 1 : 0;
        return s1_scalar_eq(pl, pr) ? 1 : 0;
    }
    return s1_scalar_eq(pl, pr) ? 1 : 0;
}

int64_t s1_str_starts_with(int64_t s_ptr, int64_t p_ptr) {
    const S1Str *s = s1_as_str(s_ptr), *p = s1_as_str(p_ptr);
    if (p->len < 0 || s->len < 0 || p->len > s->len) return 0;
    return p->len == 0 || memcmp(s->bytes, p->bytes, (size_t)p->len) == 0 ? 1 : 0;
}

int64_t s1_str_ends_with(int64_t s_ptr, int64_t p_ptr) {
    const S1Str *s = s1_as_str(s_ptr), *p = s1_as_str(p_ptr);
    if (p->len < 0 || s->len < 0 || p->len > s->len) return 0;
    return p->len == 0 || memcmp(s->bytes + (s->len - p->len), p->bytes, (size_t)p->len) == 0 ? 1 : 0;
}

static size_t s1_twoway_max_suffix(const uint8_t *x, size_t m, int rev, size_t *p_out) {
    size_t ms = (size_t)-1, j = 0u, k = 1u, p = 1u;
    while (j + k < m) {
        uint8_t a = x[j + k];
        uint8_t b = x[ms + k];
        int cmp = rev ? ((int)b - (int)a) : ((int)a - (int)b);
        if (cmp < 0) {
            j += k;
            k = 1u;
            p = j - ms;
        } else if (cmp == 0) {
            if (k != p) k += 1u;
            else { j += p; k = 1u; }
        } else {
            ms = j;
            j = ms + 1u;
            k = 1u;
            p = 1u;
        }
    }
    *p_out = p;
    return ms + 1u;
}

/* Crochemore-Perrin Two-Way O(n+m) time, O(1) space substring search (nlen >= 2). */
static int64_t s1_memmem_twoway(const uint8_t *hay, size_t hlen, const uint8_t *ndl, size_t nlen) {
    if (nlen == 0u) return 1;
    if (hlen < nlen) return 0;
    if (nlen == 1u) return memchr(hay, ndl[0], hlen) != NULL ? 1 : 0;
    size_t p1 = 1u, p2 = 1u;
    size_t l1 = s1_twoway_max_suffix(ndl, nlen, 0, &p1);
    size_t l2 = s1_twoway_max_suffix(ndl, nlen, 1, &p2);
    size_t ell = (l1 >= l2) ? l1 : l2;
    size_t p = (l1 >= l2) ? p1 : p2;
    if (memcmp(ndl, ndl + p, ell) == 0) {
        size_t pos = 0u, mem = 0u;
        while (pos <= hlen - nlen) {
            size_t i = (ell > mem) ? ell : mem;
            while (i < nlen && ndl[i] == hay[pos + i]) i += 1u;
            if (i >= nlen) {
                size_t j = ell;
                while (j > mem && ndl[j - 1u] == hay[pos + j - 1u]) j -= 1u;
                if (j <= mem) return 1;
                pos += p;
                mem = nlen - p;
            } else {
                pos += (i - ell + 1u);
                mem = 0u;
            }
        }
    } else {
        size_t q = (ell > nlen - ell ? ell : nlen - ell) + 1u;
        size_t pos = 0u;
        while (pos <= hlen - nlen) {
            size_t i = ell;
            while (i < nlen && ndl[i] == hay[pos + i]) i += 1u;
            if (i >= nlen) {
                size_t j = ell;
                while (j > 0u && ndl[j - 1u] == hay[pos + j - 1u]) j -= 1u;
                if (j == 0u) return 1;
                pos += q;
            } else {
                pos += (i - ell + 1u);
            }
        }
    }
    return 0;
}

int64_t s1_str_contains(int64_t s_ptr, int64_t needle_ptr) {
    const S1Str *s = s1_as_str(s_ptr), *n = s1_as_str(needle_ptr);
    if (n->len < 0 || s->len < 0) return 0;
    if (n->len == 0) return 1;
    if (n->len > s->len) return 0;
    uint8_t first = n->bytes[0];
    int64_t limit = s->len - n->len;
    const uint8_t *p = s->bytes;
    const uint8_t *end = s->bytes + limit + 1;
    int misses = 0;
    while (p < end) {
        const uint8_t *hit = (const uint8_t *)memchr(p, first, (size_t)(end - p));
        if (hit == NULL) return 0;
        if (n->len == 1 || memcmp(hit + 1, n->bytes + 1, (size_t)(n->len - 1)) == 0) return 1;
        p = hit + 1;
        if (n->len >= 3 && ++misses >= 8) {
            size_t rem = (size_t)((s->bytes + s->len) - p);
            if (rem < (size_t)n->len) return 0;
            return s1_memmem_twoway(p, rem, n->bytes, (size_t)n->len);
        }
    }
    return 0;
}

int64_t s1_str_replace(int64_t s_ptr, int64_t from_ptr, int64_t to_ptr) {
    const S1Str *s = s1_as_str(s_ptr), *f = s1_as_str(from_ptr), *t = s1_as_str(to_ptr);
    if (s->len < 0 || t->len < 0 || f->len <= 0 || f->len > s->len) {
        s1_rc_dup((int64_t)(uintptr_t)s);
        return (int64_t)(uintptr_t)s;
    }
    int64_t hits = 0, i = 0;
    while (i + f->len <= s->len) {
        if (memcmp(s->bytes + i, f->bytes, (size_t)f->len) == 0) { hits += 1; i += f->len; }
        else { i += 1; }
    }
    if (hits == 0) {
        s1_rc_dup((int64_t)(uintptr_t)s);
        return (int64_t)(uintptr_t)s;
    }
    int64_t delta = 0, nlen = 0;
    if (__builtin_mul_overflow(hits, t->len - f->len, &delta)
        || __builtin_add_overflow(s->len, delta, &nlen) || nlen < 0) {
        s1_oom_abort("s1_str_replace");
    }
    int asc = s1_str_is_ascii(s) && s1_str_is_ascii(t);
    S1Str *out = asc ? s1_str_alloc_ascii(nlen) : s1_str_alloc(nlen);
    int64_t pos = 0;
    i = 0;
    while (i < s->len) {
        if (i + f->len <= s->len && memcmp(s->bytes + i, f->bytes, (size_t)f->len) == 0) {
            if (t->len > 0) { memcpy(out->bytes + pos, t->bytes, (size_t)t->len); pos += t->len; }
            i += f->len;
        } else {
            out->bytes[pos++] = s->bytes[i++];
        }
    }
    if (!asc) s1_str_finalize_ascii(out);
    return (int64_t)(uintptr_t)out;
}

static inline int s1_iset_cmp(int64_t a, int64_t b) {
    if (__builtin_expect(g_s1_bigint_active == 0, 1)) return (a > b) - (a < b);
    return s1_scalar_cmp(a, b);
}

static int64_t s1_iset_contains(const S1ISet *s, int64_t val) {
    int64_t lo = 0, hi = s->len - 1;
    while (lo <= hi) {
        int64_t mid = lo + ((hi - lo) >> 1);
        int64_t a = s->pairs[mid * 2], b = s->pairs[mid * 2 + 1];
        if (s1_iset_cmp(val, a) < 0) hi = mid - 1;
        else if (s1_iset_cmp(val, b) > 0) lo = mid + 1;
        else return 1;
    }
    return 0;
}

static int64_t s1_iset_contains_ptr(int64_t ptr, int64_t val) {
    return s1_iset_contains((const S1ISet *)(uintptr_t)ptr, val);
}

static int64_t s1_iset_card_ptr(int64_t ptr) {
    const S1ISet *s = (const S1ISet *)(uintptr_t)ptr;
    if (__builtin_expect(g_s1_bigint_active == 0, 1)) {
        uint64_t total = 0u;
        int overflow = 0;
        for (int64_t i = 0; i < s->len; ++i) {
            int64_t a = s->pairs[i * 2], b = s->pairs[i * 2 + 1];
            if (b < a) continue;
            uint64_t span = (uint64_t)b - (uint64_t)a;
            if (span >= (uint64_t)INT64_MAX || total > (uint64_t)INT64_MAX - 1u - span) {
                overflow = 1;
                break;
            }
            total += span + 1u;
        }
        if (!overflow) return s1_bi_sanitize_i64((int64_t)total);
    }
    int64_t total = 0;
    for (int64_t i = 0; i < s->len; ++i) {
        int64_t a = s->pairs[i * 2], b = s->pairs[i * 2 + 1];
        if (s1_scalar_cmp(b, a) < 0) continue;
        int64_t diff = s1_int_sub_slow(b, a);
        int64_t cnt = s1_int_add_slow(diff, 1);
        s1_int_drop(diff);
        int64_t nxt = s1_int_add_slow(total, cnt);
        s1_int_drop(cnt);
        s1_int_drop(total);
        total = nxt;
    }
    return total;
}

static int64_t s1_iset_alloc_norm(int64_t *raw, int64_t n) {
    /* Insertion/shell sort by lo then hi (interval lists are small-to-medium, O(n log n) shell gap) */
    for (int64_t gap = n >> 1; gap > 0; gap >>= 1) {
        for (int64_t i = gap; i < n; ++i) {
            int64_t klo = raw[i * 2], khi = raw[i * 2 + 1], j = i;
            while (j >= gap) {
                int c0 = s1_iset_cmp(raw[(j - gap) * 2], klo);
                if (c0 < 0 || (c0 == 0 && s1_iset_cmp(raw[(j - gap) * 2 + 1], khi) <= 0)) break;
                raw[j * 2] = raw[(j - gap) * 2];
                raw[j * 2 + 1] = raw[(j - gap) * 2 + 1];
                j -= gap;
            }
            raw[j * 2] = klo;
            raw[j * 2 + 1] = khi;
        }
    }
    int64_t m = 0;
    for (int64_t i = 0; i < n; ++i) {
        int64_t a = raw[i * 2], b = raw[i * 2 + 1];
        if (s1_iset_cmp(a, b) > 0) continue;
        if (m == 0) {
            raw[0] = a; raw[1] = b; m = 1;
        } else {
            int64_t prev_hi = raw[(m - 1) * 2 + 1];
            int adj;
            if (__builtin_expect(g_s1_bigint_active == 0, 1)) {
                adj = (prev_hi == INT64_MAX || a <= prev_hi + 1);
            } else {
                int64_t prev_p1 = s1_int_add_slow(prev_hi, 1);
                adj = (s1_scalar_cmp(a, prev_p1) <= 0);
                s1_int_drop(prev_p1);
            }
            if (adj) {
                if (s1_iset_cmp(b, prev_hi) > 0) raw[(m - 1) * 2 + 1] = b;
            } else {
                raw[m * 2] = a; raw[m * 2 + 1] = b; m += 1;
            }
        }
    }
    S1ISet *out = (S1ISet *)s1_rc_alloc_raw(
        sizeof(S1ISet) + (size_t)(m * 2) * sizeof(int64_t),
        s1_meta_pack(S1_KIND_STR, S1_AUX_ISET, 0u)
    );
    out->len = m;
    if (m > 0) {
        memcpy(out->pairs, raw, (size_t)(m * 2) * sizeof(int64_t));
        if (g_s1_bigint_active != 0) {
            for (int64_t i = 0; i < m * 2; ++i) s1_int_dup(out->pairs[i]);
        }
    }
    return (int64_t)(uintptr_t)out;
}

static const struct { S1RcHdr hdr; int64_t len; } g_empty_iset_obj = {
    { S1_RC_IMMORTAL, ((uint64_t)S1_KIND_STR) | (((uint64_t)S1_AUX_ISET) << 3) },
    0
};

/* C117 + Q154 + E445: OS-independent immortal rodata string recognition across arbitrary
 * multi-object links via linker-synthesized section bounds (`__start_s1_rodata`/`__stop_s1_rodata`
 * on ELF, `section$start$`/`section$end$` on Mach-O, grouped `.rdata$1`/`.rdata$2`/`.rdata$3` on
 * COFF) plus weak legacy `s1_rodata_start`/`s1_rodata_end` fallback and dynamic DSO registration. */
#if defined(__ELF__) && (defined(__GNUC__) || defined(__clang__))
extern const uint8_t __start_s1_rodata[] __attribute__((weak));
extern const uint8_t __stop_s1_rodata[] __attribute__((weak));
extern const uint8_t s1_rodata_start[] __attribute__((weak));
extern const uint8_t s1_rodata_end[] __attribute__((weak));
#elif defined(__APPLE__) && (defined(__GNUC__) || defined(__clang__))
extern const uint8_t s1_rodata_start[] __asm("section$start$__TEXT$__const");
extern const uint8_t s1_rodata_end[] __asm("section$end$__TEXT$__const");
#elif defined(_MSC_VER)
#pragma section(".rdata$1", read)
#pragma section(".rdata$3", read)
__declspec(allocate(".rdata$1")) static const uint8_t s1_rodata_start[1] = { 0u };
__declspec(allocate(".rdata$3")) static const uint8_t s1_rodata_end[1]   = { 0u };
#elif defined(_WIN32) && (defined(__GNUC__) || defined(__clang__))
__attribute__((section(".rdata$1"), used)) static const uint8_t s1_rodata_start[1] = { 0u };
__attribute__((section(".rdata$3"), used)) static const uint8_t s1_rodata_end[1]   = { 0u };
#elif defined(__GNUC__) || defined(__clang__)
__attribute__((weak)) const uint8_t s1_rodata_start[1] = { 0u };
__attribute__((weak)) const uint8_t s1_rodata_end[1]   = { 0u };
#else
static const uint8_t s1_rodata_start[1] = { 0u };
static const uint8_t s1_rodata_end[1]   = { 0u };
#endif

typedef struct S1RoSeg {
    uintptr_t lo;
    uintptr_t hi;
} S1RoSeg;

static uintptr_t g_s1_ro_sym_lo = 0u;
static uintptr_t g_s1_ro_sym_hi = 0u;
static int g_s1_ro_sym_init = 0;

static S1RoSeg *g_s1_ro_reg = NULL;
static size_t g_s1_ro_reg_len = 0u;
static size_t g_s1_ro_reg_cap = 0u;

static S1RoSeg *g_s1_ro_segs = NULL;
static size_t g_s1_ro_segs_len = 0u;
static size_t g_s1_ro_segs_cap = 0u;
static int g_s1_ro_segs_init = 0;

static inline uintptr_t s1_opaque_sym_addr(const void *p) {
    volatile uintptr_t v = (uintptr_t)p;
    return v;
}

static void s1_ro_sym_init(void) {
    g_s1_ro_sym_init = 1;
    uintptr_t lo = 0u;
    uintptr_t hi = 0u;
#if defined(__ELF__) && (defined(__GNUC__) || defined(__clang__))
    lo = s1_opaque_sym_addr(__start_s1_rodata);
    hi = s1_opaque_sym_addr(__stop_s1_rodata);
    if (!(lo != 0u && hi > lo)) {
        lo = s1_opaque_sym_addr(s1_rodata_start);
        hi = s1_opaque_sym_addr(s1_rodata_end);
    }
#else
    lo = s1_opaque_sym_addr(s1_rodata_start);
    hi = s1_opaque_sym_addr(s1_rodata_end);
#endif
    if (lo != 0u && hi > lo && (hi - lo) >= sizeof(S1RcHdr) + sizeof(int64_t)) {
        g_s1_ro_sym_lo = lo;
        g_s1_ro_sym_hi = hi;
    } else {
        g_s1_ro_sym_lo = 0u;
        g_s1_ro_sym_hi = 0u;
    }
}

void s1_rodata_register_range(const void *lo, const void *hi) {
    uintptr_t a = (uintptr_t)lo, b = (uintptr_t)hi;
    if (a == 0u || b <= a) return;
    for (size_t i = 0u; i < g_s1_ro_reg_len; ++i) {
        if (g_s1_ro_reg[i].lo == a && g_s1_ro_reg[i].hi == b) return;
    }
    if (g_s1_ro_reg_len == g_s1_ro_reg_cap) {
        size_t ncap = g_s1_ro_reg_cap == 0u ? 8u : g_s1_ro_reg_cap * 2u;
        if (ncap > SIZE_MAX / sizeof(S1RoSeg)) s1_oom_abort("s1_rodata_register_range");
        S1RoSeg *nr = (S1RoSeg *)realloc(g_s1_ro_reg, ncap * sizeof(S1RoSeg));
        if (nr == NULL) s1_oom_abort("s1_rodata_register_range");
        g_s1_ro_reg = nr;
        g_s1_ro_reg_cap = ncap;
    }
    g_s1_ro_reg[g_s1_ro_reg_len].lo = a;
    g_s1_ro_reg[g_s1_ro_reg_len].hi = b;
    g_s1_ro_reg_len += 1u;
}

static void s1_rodata_atexit_free(void) {
    free(g_s1_ro_reg);
    g_s1_ro_reg = NULL;
    g_s1_ro_reg_len = 0u;
    g_s1_ro_reg_cap = 0u;
    free(g_s1_ro_segs);
    g_s1_ro_segs = NULL;
    g_s1_ro_segs_len = 0u;
    g_s1_ro_segs_cap = 0u;
    g_s1_ro_segs_init = 0;
}

static void s1_ro_segs_push(uintptr_t lo, uintptr_t hi) {
    if (hi <= lo) return;
    if (g_s1_ro_segs_len == g_s1_ro_segs_cap) {
        size_t ncap = g_s1_ro_segs_cap == 0u ? 64u : g_s1_ro_segs_cap * 2u;
        if (ncap > SIZE_MAX / sizeof(S1RoSeg)) return;
        S1RoSeg *ns = (S1RoSeg *)realloc(g_s1_ro_segs, ncap * sizeof(S1RoSeg));
        if (ns == NULL) return;
        g_s1_ro_segs = ns;
        g_s1_ro_segs_cap = ncap;
    }
    g_s1_ro_segs[g_s1_ro_segs_len].lo = lo;
    g_s1_ro_segs[g_s1_ro_segs_len].hi = hi;
    g_s1_ro_segs_len += 1u;
}

static void s1_ro_segs_load_fallback(void) {
    g_s1_ro_segs_init = 1;
    g_s1_ro_segs_len = 0u;
#if defined(S1_DISABLE_OS_RODATA_FALLBACK)
    return;
#elif defined(__linux__)
    FILE *fp = fopen("/proc/self/maps", "r");
    if (fp == NULL) return;
    char line[512];
    while (fgets(line, (int)sizeof(line), fp) != NULL) {
        unsigned long long lo = 0ULL, hi = 0ULL;
        char perms[8];
        memset(perms, 0, sizeof(perms));
        if (sscanf(line, "%llx-%llx %4s", &lo, &hi, perms) == 3) {
            if (perms[0] == 'r' && perms[1] == '-' && (perms[2] == '-' || perms[2] == 'x') && hi > lo) {
                s1_ro_segs_push((uintptr_t)lo, (uintptr_t)hi);
            }
        }
    }
    fclose(fp);
#elif defined(__APPLE__)
    mach_vm_address_t addr = 0;
    mach_vm_size_t size = 0;
    for (;;) {
        vm_region_basic_info_data_64_t info;
        mach_msg_type_number_t count = VM_REGION_BASIC_INFO_COUNT_64;
        mach_port_t obj_name = MACH_PORT_NULL;
        kern_return_t kr = mach_vm_region(
            mach_task_self(),
            &addr,
            &size,
            VM_REGION_BASIC_INFO_64,
            (vm_region_info_t)&info,
            &count,
            &obj_name
        );
        if (kr != KERN_SUCCESS) break;
        if (obj_name != MACH_PORT_NULL) mach_port_deallocate(mach_task_self(), obj_name);
        if ((info.protection & VM_PROT_READ) != 0 && (info.protection & VM_PROT_WRITE) == 0 && size > 0u) {
            s1_ro_segs_push((uintptr_t)addr, (uintptr_t)(addr + size));
        }
        if (size == 0u || addr > UINTPTR_MAX - size) break;
        addr += size;
    }
#endif
}

static int s1_check_rodata_str_in_bounds(uintptr_t u, uintptr_t lo, uintptr_t hi) {
    if (u >= lo + sizeof(S1RcHdr) && u + sizeof(int64_t) <= hi) {
        const S1RcHdr *h = s1_chdr((const void *)u);
        if (h->rc != S1_RC_IMMORTAL) return 0;
        uint64_t m = h->meta;
        if (m != (uint64_t)S1_KIND_STR && m != ((uint64_t)S1_KIND_STR | S1_STR_META_ASCII)) return 0;
        const S1Str *s = (const S1Str *)u;
        if (s->len < 0) return 0;
        uintptr_t end_off = (uintptr_t)s->len + 1u;
        if (end_off > hi - (u + sizeof(int64_t))) return 0;
        return s->bytes[s->len] == 0u ? 1 : 0;
    }
    return 0;
}

static int s1_is_immortal_rodata_str(int64_t w) {
    if (w == 0 || (w & 7) != 0) return 0;
    if ((((uint64_t)w & S1_BI_TAG_MASK) == S1_BI_TAG_VAL)) return 0;
    uintptr_t u = (uintptr_t)w;
    if (u < (uintptr_t)0x1000u) return 0;
    if (__builtin_expect(!g_s1_ro_sym_init, 0)) s1_ro_sym_init();
    if (g_s1_ro_sym_hi > g_s1_ro_sym_lo) {
        if (u >= g_s1_ro_sym_lo && u < g_s1_ro_sym_hi) {
            return s1_check_rodata_str_in_bounds(u, g_s1_ro_sym_lo, g_s1_ro_sym_hi);
        }
    }
    for (size_t i = 0u; i < g_s1_ro_reg_len; ++i) {
        uintptr_t lo = g_s1_ro_reg[i].lo, hi = g_s1_ro_reg[i].hi;
        if (u >= lo && u < hi) return s1_check_rodata_str_in_bounds(u, lo, hi);
    }
    if (g_s1_ro_sym_hi > g_s1_ro_sym_lo) return 0;
#if defined(S1_DISABLE_OS_RODATA_FALLBACK)
    return 0;
#elif defined(_WIN32)
    MEMORY_BASIC_INFORMATION mbi;
    if (VirtualQuery((LPCVOID)u, &mbi, sizeof(mbi)) == 0u) return 0;
    if (mbi.State != MEM_COMMIT) return 0;
    DWORD prot = mbi.Protect & 0xFFu;
    if (prot != PAGE_READONLY && prot != PAGE_EXECUTE_READ) return 0;
    uintptr_t lo = (uintptr_t)mbi.BaseAddress;
    return s1_check_rodata_str_in_bounds(u, lo, lo + (uintptr_t)mbi.RegionSize);
#elif defined(__linux__) || defined(__APPLE__)
    if (!g_s1_ro_segs_init) s1_ro_segs_load_fallback();
    for (size_t i = 0u; i < g_s1_ro_segs_len; ++i) {
        uintptr_t lo = g_s1_ro_segs[i].lo, hi = g_s1_ro_segs[i].hi;
        if (u >= lo && u < hi) return s1_check_rodata_str_in_bounds(u, lo, hi);
    }
    return 0;
#else
    return 0;
#endif
}

static int s1_is_live_rt_obj(int64_t w) {
    if (w == 0 || (w & 7) != 0) return 0;
    if ((((uint64_t)w & S1_BI_TAG_MASK) == S1_BI_TAG_VAL)) return 0;
    if (w == (int64_t)(uintptr_t)g_empty_str_ptr
        || w == (int64_t)(uintptr_t)g_empty_arr_ptr
        || w == (int64_t)(uintptr_t)&g_empty_iset_obj.len) {
        return 1;
    }
    if (s1_is_live_heap_obj(w)) return 1;
    return s1_is_immortal_rodata_str(w);
}

int64_t s1_iset_empty(void) { return (int64_t)(uintptr_t)&g_empty_iset_obj.len; }

int64_t s1_iset_from_arr_ints(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t n = a->len;
    if (n <= 0) return s1_iset_alloc_norm(NULL, 0);
    int64_t *raw = (int64_t *)malloc((size_t)(n * 2) * sizeof(int64_t));
    if (!raw) s1_oom_abort("s1_iset_from_arr_ints");
    for (int64_t i = 0; i < n; ++i) {
        int64_t el = s1_arr_at(a, i);
        raw[i * 2] = el;
        raw[i * 2 + 1] = el;
    }
    int64_t res = s1_iset_alloc_norm(raw, n);
    free(raw);
    return res;
}

int64_t s1_iset_from_arr_ranges(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t n = a->len;
    if (n <= 0) return s1_iset_alloc_norm(NULL, 0);
    int64_t *raw = (int64_t *)malloc((size_t)(n * 2) * sizeof(int64_t));
    if (!raw) s1_oom_abort("s1_iset_from_arr_ranges");
    int64_t cnt = 0;
    for (int64_t i = 0; i < n; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (el == 0) continue;
        if (s1_rt_strict_on()) s1_strict_audit_ptr(el, "s1_iset_from_arr_ranges");
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)el);
        uint32_t k = s1_hdr_kind(h);
        if (k == S1_KIND_PAIR || (k == S1_KIND_BOX && s1_hdr_aux(h) >= 2u)) {
            const int64_t *p = (const int64_t *)(uintptr_t)el;
            if (s1_iset_cmp(p[0], p[1]) <= 0) { raw[cnt * 2] = p[0]; raw[cnt * 2 + 1] = p[1]; cnt += 1; }
        }
    }
    int64_t res = s1_iset_alloc_norm(raw, cnt);
    free(raw);
    return res;
}

int64_t s1_iset_from_arr_mixed(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t n = a->len;
    if (n <= 0) return s1_iset_alloc_norm(NULL, 0);
    int64_t *raw = (int64_t *)malloc((size_t)(n * 2) * sizeof(int64_t));
    if (!raw) s1_oom_abort("s1_iset_from_arr_mixed");
    int64_t cnt = 0;
    for (int64_t i = 0; i < n; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (el == 0) continue;
        if (s1_rt_strict_on()) s1_strict_audit_ptr(el, "s1_iset_from_arr_mixed");
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)el);
        if (s1_hdr_kind(h) == S1_KIND_PAIR) {
            const int64_t *p = (const int64_t *)(uintptr_t)el;
            if (s1_pair_w1_is_rc(h, p)) {
                int64_t pay = p[1];
                if (pay != 0) {
                    if (s1_rt_strict_on()) s1_strict_audit_ptr(pay, "s1_iset_from_arr_mixed.pay");
                    const S1RcHdr *hp = s1_chdr((const void *)(uintptr_t)pay);
                    uint32_t kp = s1_hdr_kind(hp);
                    if (kp == S1_KIND_PAIR || (kp == S1_KIND_BOX && s1_hdr_aux(hp) >= 2u)) {
                        const int64_t *pp = (const int64_t *)(uintptr_t)pay;
                        if (s1_iset_cmp(pp[0], pp[1]) <= 0) { raw[cnt * 2] = pp[0]; raw[cnt * 2 + 1] = pp[1]; cnt += 1; }
                    }
                }
            } else {
                raw[cnt * 2] = p[1]; raw[cnt * 2 + 1] = p[1]; cnt += 1;
            }
        }
    }
    int64_t res = s1_iset_alloc_norm(raw, cnt);
    free(raw);
    return res;
}

int64_t s1_iset_from_arr(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t n = a->len;
    if (n <= 0) return s1_iset_alloc_norm(NULL, 0);
    if (!s1_arr_elem_rc(a)) return s1_iset_from_arr_ints(arr_ptr);
    int64_t *raw = (int64_t *)malloc((size_t)(n * 2) * sizeof(int64_t));
    if (!raw) s1_oom_abort("s1_iset_from_arr");
    int64_t cnt = 0;
    for (int64_t i = 0; i < n; ++i) {
        int64_t el = s1_arr_at(a, i);
        if (el == 0) continue;
        if (s1_rt_strict_on()) s1_strict_audit_ptr(el, "s1_iset_from_arr");
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)el);
        uint32_t k = s1_hdr_kind(h);
        if (k == S1_KIND_PAIR) {
            const int64_t *p = (const int64_t *)(uintptr_t)el;
            if (s1_hdr_aux(h) == S1_PAIR_NONE && s1_hdr_hi48(h) == S1_PAIR_HI_RANGE) {
                if (s1_iset_cmp(p[0], p[1]) <= 0) { raw[cnt * 2] = p[0]; raw[cnt * 2 + 1] = p[1]; cnt += 1; }
                continue;
            }
            if (s1_pair_w1_is_rc(h, p)) {
                int64_t pay = p[1];
                if (pay != 0) {
                    const S1RcHdr *hp = s1_chdr((const void *)(uintptr_t)pay);
                    uint32_t kp = s1_hdr_kind(hp);
                    if (kp == S1_KIND_PAIR || (kp == S1_KIND_BOX && s1_hdr_aux(hp) >= 2u)) {
                        const int64_t *pp = (const int64_t *)(uintptr_t)pay;
                        if (s1_iset_cmp(pp[0], pp[1]) <= 0) { raw[cnt * 2] = pp[0]; raw[cnt * 2 + 1] = pp[1]; cnt += 1; }
                        continue;
                    }
                }
            }
            raw[cnt * 2] = p[1]; raw[cnt * 2 + 1] = p[1]; cnt += 1;
            continue;
        }
        if (k == S1_KIND_BOX && s1_hdr_aux(h) >= 2u) {
            const int64_t *p = (const int64_t *)(uintptr_t)el;
            if (s1_iset_cmp(p[0], p[1]) <= 0) { raw[cnt * 2] = p[0]; raw[cnt * 2 + 1] = p[1]; cnt += 1; }
            continue;
        }
    }
    int64_t res = s1_iset_alloc_norm(raw, cnt);
    free(raw);
    return res;
}

static int64_t s1_iset_union_impl(const S1ISet *a, const S1ISet *b) {
    int64_t tot = a->len + b->len;
    if (tot == 0) return s1_iset_alloc_norm(NULL, 0);
    int64_t *raw = (int64_t *)malloc((size_t)(tot * 2) * sizeof(int64_t));
    if (!raw) s1_oom_abort("s1_iset_union_impl");
    if (a->len > 0) memcpy(raw, a->pairs, (size_t)(a->len * 2) * sizeof(int64_t));
    if (b->len > 0) memcpy(raw + a->len * 2, b->pairs, (size_t)(b->len * 2) * sizeof(int64_t));
    int64_t res = s1_iset_alloc_norm(raw, tot);
    free(raw);
    return res;
}

static int64_t s1_iset_intersect_impl(const S1ISet *a, const S1ISet *b) {
    int64_t cap = a->len + b->len;
    if (cap == 0) return s1_iset_alloc_norm(NULL, 0);
    int64_t *raw = (int64_t *)malloc((size_t)(cap * 2) * sizeof(int64_t));
    if (!raw) s1_oom_abort("s1_iset_intersect_impl");
    int64_t i = 0, j = 0, cnt = 0;
    while (i < a->len && j < b->len) {
        int64_t alo = a->pairs[i * 2], ahi = a->pairs[i * 2 + 1];
        int64_t blo = b->pairs[j * 2], bhi = b->pairs[j * 2 + 1];
        int64_t lo = s1_iset_cmp(alo, blo) > 0 ? alo : blo;
        int64_t hi = s1_iset_cmp(ahi, bhi) < 0 ? ahi : bhi;
        if (s1_iset_cmp(lo, hi) <= 0) { raw[cnt * 2] = lo; raw[cnt * 2 + 1] = hi; cnt += 1; }
        if (s1_iset_cmp(ahi, bhi) < 0) i += 1; else j += 1;
    }
    int64_t res = s1_iset_alloc_norm(raw, cnt);
    free(raw);
    return res;
}

static int64_t s1_iset_diff_impl(const S1ISet *a, const S1ISet *b) {
    int64_t cap = a->len + b->len + 1;
    int64_t *raw = (int64_t *)malloc((size_t)(cap * 2) * sizeof(int64_t));
    if (!raw) s1_oom_abort("s1_iset_diff_impl");
    int64_t cnt = 0, j = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t cur = a->pairs[i * 2], ahi = a->pairs[i * 2 + 1];
        s1_int_dup(cur);
        while (j < b->len && s1_iset_cmp(b->pairs[j * 2 + 1], cur) < 0) j += 1;
        int64_t k = j;
        int exhausted = 0;
        while (k < b->len && s1_iset_cmp(b->pairs[k * 2], ahi) <= 0) {
            int64_t blo = b->pairs[k * 2], bhi = b->pairs[k * 2 + 1];
            if (s1_iset_cmp(blo, cur) > 0) {
                int64_t end_v = s1_int_sub_slow(blo, 1);
                s1_int_dup(cur);
                raw[cnt * 2] = cur;
                raw[cnt * 2 + 1] = end_v;
                cnt += 1;
            }
            if (s1_iset_cmp(bhi, ahi) >= 0) { exhausted = 1; break; }
            int64_t next_cur = s1_int_add_slow(bhi, 1);
            s1_int_drop(cur);
            cur = next_cur;
            k += 1;
        }
        if (!exhausted && s1_iset_cmp(cur, ahi) <= 0) {
            s1_int_dup(cur);
            s1_int_dup(ahi);
            raw[cnt * 2] = cur;
            raw[cnt * 2 + 1] = ahi;
            cnt += 1;
        }
        s1_int_drop(cur);
    }
    int64_t res = s1_iset_alloc_norm(raw, cnt);
    if (g_s1_bigint_active != 0) {
        for (int64_t i = 0; i < cnt * 2; ++i) s1_int_drop(raw[i]);
    }
    free(raw);
    return res;
}

int64_t s1_coll_contains_typed(int64_t coll_ptr, int64_t val, int64_t mode) {
    if (coll_ptr == 0) return 0;
    if (!s1_is_live_rt_obj(coll_ptr)) return s1_elem_eq_typed_rc(coll_ptr, val, mode, 0, 0) ? 1 : 0;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)coll_ptr);
    uint32_t k = s1_hdr_kind(h);
    if (s1_is_iset(h)) return s1_iset_contains((const S1ISet *)(uintptr_t)coll_ptr, val);
    if (k == S1_KIND_ARR) return s1_arr_contains(coll_ptr, val, mode);
    if (k == S1_KIND_MAP_NODE) {
        return s1_map_contains(coll_ptr, val, s1_m_kkind((const S1MapNode *)(uintptr_t)coll_ptr));
    }
    if (k == S1_KIND_STR) return s1_str_contains(coll_ptr, val);
    if (k == S1_KIND_PAIR) {
        const int64_t *p = (const int64_t *)(uintptr_t)coll_ptr;
        uint32_t aux = s1_hdr_aux(h);
        if (mode == 0 && aux == S1_PAIR_NONE && s1_hdr_hi48(h) == S1_PAIR_HI_RANGE) {
            return (s1_scalar_cmp(val, p[0]) >= 0 && s1_scalar_cmp(val, p[1]) <= 0) ? 1 : 0;
        }
        int w0_rc = (aux == S1_PAIR_W0_RC || aux == S1_PAIR_BOTH_RC) ? 1 : 0;
        int w1_rc = s1_pair_w1_is_rc(h, p) ? 1 : 0;
        int v_rc0 = (mode == S1_EQ_MODE_F64) ? 0 : w0_rc;
        int v_rc1 = (mode == S1_EQ_MODE_F64) ? 0 : w1_rc;
        return (s1_elem_eq_typed_rc(p[0], val, mode, w0_rc, v_rc0)
                || s1_elem_eq_typed_rc(p[1], val, mode, w1_rc, v_rc1)) ? 1 : 0;
    }
    if (k == S1_KIND_BOX) {
        uint32_t nw = s1_hdr_aux(h);
        const int64_t *p = (const int64_t *)(uintptr_t)coll_ptr;
        for (uint32_t i = 0; i < nw; ++i) {
            int src = s1_box_slot_is_rc(h, p, i) ? 1 : 0;
            int v_rc = (mode == S1_EQ_MODE_F64) ? 0 : src;
            if (s1_elem_eq_typed_rc(p[i], val, mode, src, v_rc)) return 1;
        }
        return 0;
    }
    return 0;
}

int64_t s1_coll_contains(int64_t coll_ptr, int64_t val) {
    return s1_coll_contains_typed(coll_ptr, val, 0);
}

/* C115: never guess Set vs Map from values (`s1_map_all_vals_one` removed).
 * map_mode: 0 = inspect S1_MAP_FLAG_SET header bit, 1 = forced Set (keys), 2 = forced Map (vals). */
static S1Word s1_coll_reduce_mode(int64_t coll_ptr, int64_t clo_ptr, int64_t none_tag, int map_mode) {
    S1Word out = {none_tag, 0};
    if (coll_ptr == 0 || !s1_is_live_rt_obj(coll_ptr)) return out;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)coll_ptr);
    uint32_t k = s1_hdr_kind(h);
    if (k == S1_KIND_ARR) return s1_arr_reduce(coll_ptr, clo_ptr, none_tag);
    if (s1_is_iset(h)) {
        const S1ISet *s = (const S1ISet *)(uintptr_t)coll_ptr;
        if (s->len <= 0) return out;
        const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
        S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
        int64_t env = clo[1];
        int env_rc = s1_clo_env_is_rc(clo_ptr);
        int have = 0;
        int64_t acc = 0;
        for (int64_t i = 0; i < s->len; ++i) {
            int64_t lo = s->pairs[i * 2], hi = s->pairs[i * 2 + 1];
            if (s1_iset_cmp(lo, hi) > 0) continue;
            if (!s1_is_bi(lo) && !s1_is_bi(hi)) {
                for (int64_t v = lo; ; ++v) {
                    if (!have) { acc = v; have = 1; }
                    else {
                        if (env_rc) s1_rc_dup(env);
                        acc = fn(env, acc, v);
                    }
                    if (v == hi) break;
                }
            } else {
                int64_t cur = lo;
                s1_int_dup(cur);
                while (s1_scalar_cmp(cur, hi) <= 0) {
                    if (!have) { s1_int_dup(cur); acc = cur; have = 1; }
                    else {
                        if (env_rc) s1_rc_dup(env);
                        s1_int_dup(cur);
                        acc = fn(env, acc, cur);
                    }
                    int64_t nxt = s1_int_add_slow(cur, 1);
                    s1_int_drop(cur);
                    cur = nxt;
                }
                s1_int_drop(cur);
            }
        }
        if (!have) return out;
        out.tag = 0;
        out.val = acc;
        return out;
    }
    if (k == S1_KIND_MAP_NODE) {
        int is_set = (map_mode == 1)
            ? 1
            : ((map_mode == 2) ? 0 : (((s1_hdr_aux(h) & S1_MAP_FLAG_SET) != 0u) ? 1 : 0));
        int64_t arr = is_set ? s1_map_to_keys_arr(coll_ptr) : s1_map_to_vals_arr(coll_ptr);
        out = s1_arr_reduce(arr, clo_ptr, none_tag);
        s1_rc_drop(arr);
        return out;
    }
    if (k == S1_KIND_PAIR && s1_hdr_aux(h) == S1_PAIR_NONE && s1_hdr_hi48(h) == S1_PAIR_HI_RANGE) {
        const int64_t *p = (const int64_t *)(uintptr_t)coll_ptr;
        int64_t lo = p[0], hi = p[1];
        if (s1_scalar_cmp(lo, hi) > 0) return out;
        const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
        S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
        int64_t env = clo[1];
        int env_rc = s1_clo_env_is_rc(clo_ptr);
        int64_t acc;
        if (!s1_is_bi(lo) && !s1_is_bi(hi)) {
            acc = lo;
            for (int64_t v = lo; v < hi; ) {
                ++v;
                if (env_rc) s1_rc_dup(env);
                acc = fn(env, acc, v);
            }
        } else {
            acc = lo;
            s1_int_dup(acc);
            int64_t cur = s1_int_add_slow(lo, 1);
            while (s1_scalar_cmp(cur, hi) <= 0) {
                if (env_rc) s1_rc_dup(env);
                s1_int_dup(cur);
                acc = fn(env, acc, cur);
                int64_t nxt = s1_int_add_slow(cur, 1);
                s1_int_drop(cur);
                cur = nxt;
            }
            s1_int_drop(cur);
        }
        out.tag = 0;
        out.val = acc;
        return out;
    }
    if (k == S1_KIND_BOX || k == S1_KIND_BOX_BIG || k == S1_KIND_PAIR) {
        size_t nw = (k == S1_KIND_PAIR)
            ? 2u
            : (k == S1_KIND_BOX_BIG ? (size_t)s1_hdr_hi48(h) : (size_t)s1_hdr_aux(h));
        if (nw == 0u) return out;
        const int64_t *p = (const int64_t *)(uintptr_t)coll_ptr;
        const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
        S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
        int64_t env = clo[1];
        int env_rc = s1_clo_env_is_rc(clo_ptr);
        uint32_t s0_rc = (k == S1_KIND_PAIR)
            ? (uint32_t)(s1_hdr_aux(h) == S1_PAIR_W0_RC || s1_hdr_aux(h) == S1_PAIR_BOTH_RC)
            : (uint32_t)s1_box_slot_is_rc(h, p, 0u);
        int64_t acc = p[0];
        s1_dup_elem(acc, s0_rc);
        for (size_t i = 1u; i < nw; ++i) {
            if (env_rc) s1_rc_dup(env);
            uint32_t si_rc = (k == S1_KIND_PAIR)
                ? (uint32_t)s1_pair_w1_is_rc(h, p)
                : (uint32_t)s1_box_slot_is_rc(h, p, (uint32_t)i);
            s1_dup_elem(p[i], si_rc);
            acc = fn(env, acc, p[i]);
        }
        out.tag = 0;
        out.val = acc;
        return out;
    }
    return out;
}

S1Word s1_coll_reduce(int64_t coll_ptr, int64_t clo_ptr, int64_t none_tag) {
    return s1_coll_reduce_mode(coll_ptr, clo_ptr, none_tag, 0);
}

S1Word s1_set_reduce(int64_t coll_ptr, int64_t clo_ptr, int64_t none_tag) {
    return s1_coll_reduce_mode(coll_ptr, clo_ptr, none_tag, 1);
}

S1Word s1_map_reduce(int64_t coll_ptr, int64_t clo_ptr, int64_t none_tag) {
    return s1_coll_reduce_mode(coll_ptr, clo_ptr, none_tag, 2);
}

int64_t s1_arr_zip(int64_t a_ptr, int64_t b_ptr) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : g_empty_arr_ptr;
    int64_t n = a->len < b->len ? a->len : b->len;
    uint32_t rca = s1_arr_elem_rc(a), rcb = s1_arr_elem_rc(b);
    int64_t mask = (rca ? 1LL : 0LL) | (rcb ? 2LL : 0LL);
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < n; ++i) {
        int64_t va = s1_arr_at(a, i), vb = s1_arr_at(b, i);
        s1_dup_elem(va, rca);
        s1_dup_elem(vb, rcb);
        int64_t pr = s1_box_alloc(2, mask);
        int64_t *ws = (int64_t *)(uintptr_t)pr;
        ws[0] = va;
        ws[1] = vb;
        out = s1_arr_push_rc(out, pr, 1);
    }
    return out;
}

int64_t s1_arr_foldr(int64_t arr_ptr, int64_t init, int64_t clo_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    S1Clo2 fn = (S1Clo2)(uintptr_t)clo[0];
    int64_t env = clo[1];
    int env_rc = s1_clo_env_is_rc(clo_ptr);
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t acc = init;
    for (int64_t i = a->len - 1; i >= 0; --i) {
        int64_t el = s1_arr_at(a, i);
        if (env_rc) s1_rc_dup(env);
        s1_dup_elem(el, erc);
        acc = fn(env, el, acc);
    }
    return acc;
}

int64_t s1_zset_add(int64_t a_ptr, int64_t b_ptr);
int64_t s1_zset_negate(int64_t z_ptr);

static int s1_arr_is_zset_stream(const S1Arr *a);

int64_t s1_arr_integrate(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty(), acc = 0;
    if (erc) {
        if (!s1_arr_is_zset_stream(a)) {
            s1_rt_fatal("s1_arr_integrate", "integrate on RC arrays requires Z-set elements");
        }
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t next = s1_zset_add(acc, s1_arr_at(a, i));
            s1_rc_drop(acc);
            acc = next;
            if (acc) s1_rc_dup(acc);
            out = s1_arr_push_rc(out, acc, 1);
        }
        s1_rc_drop(acc);
        return out;
    }
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t next = s1_int_add_slow(acc, s1_arr_at(a, i));
        if (g_s1_bigint_active != 0) {
            s1_int_drop(acc);
            s1_int_dup(next);
        }
        acc = next;
        out = s1_arr_push_rc(out, acc, 0);
    }
    if (g_s1_bigint_active != 0) s1_int_drop(acc);
    return out;
}

int64_t s1_arr_differentiate(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t out = s1_arr_empty(), prev = 0;
    if (erc) {
        if (!s1_arr_is_zset_stream(a)) {
            s1_rt_fatal("s1_arr_differentiate", "differentiate on RC arrays requires Z-set elements");
        }
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t cur = s1_arr_at(a, i);
            int64_t neg = s1_zset_negate(prev);
            int64_t diff = s1_zset_add(cur, neg);
            s1_rc_drop(neg);
            out = s1_arr_push_rc(out, diff, 1);
            prev = cur;
        }
        return out;
    }
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t cur = s1_arr_at(a, i);
        int64_t diff = s1_int_sub_slow(cur, prev);
        out = s1_arr_push_rc(out, diff, 0);
        prev = cur;
    }
    return out;
}

int64_t s1_arr_integrate_f64(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t out = s1_arr_empty();
    double acc = 0.0;
    for (int64_t i = 0; i < a->len; ++i) {
        acc += s1_f64_from_bits(s1_arr_at(a, i));
        out = s1_arr_push_rc(out, s1_f64_to_bits(acc), 0);
    }
    return out;
}

int64_t s1_arr_differentiate_f64(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t out = s1_arr_empty();
    double prev = 0.0;
    for (int64_t i = 0; i < a->len; ++i) {
        double cur = s1_f64_from_bits(s1_arr_at(a, i));
        out = s1_arr_push_rc(out, s1_f64_to_bits(cur - prev), 0);
        prev = cur;
    }
    return out;
}

int64_t s1_zset_distinct(int64_t z_ptr);
static int64_t s1_zset_join_wave_altneu(int64_t da, int64_t b_prev, int64_t a_cur, int64_t db);

static int s1_arr_is_zset_stream(const S1Arr *a) {
    uint32_t erc = s1_arr_elem_rc(a);
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t v = s1_arr_at(a, i);
        if (v == 0) continue;
        if (!erc || !s1_is_live_heap_obj(v)) return 0;
        if (s1_hdr_kind(s1_chdr((const void *)(uintptr_t)v)) != S1_KIND_MAP_NODE) return 0;
    }
    return 1;
}

static inline uint64_t s1_mix_u64(uint64_t x) {
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}

static inline uint64_t s1_bi_hash_ptr(const S1BigInt *bi) {
    int64_t iv = 0;
    if (s1_bi_fits_i64(bi, &iv)) return s1_mix_u64((uint64_t)iv);
    uint64_t h = s1_mix_u64(((uint64_t)(uint32_t)bi->sign << 32) ^ (uint64_t)bi->len ^ 0x424947494E540001ULL);
    for (uint32_t i = 0u; i < bi->len; ++i) {
        h = s1_mix_u64(h ^ ((uint64_t)bi->limbs[i] + 0x9E3779B97F4A7C15ULL));
    }
    return h;
}

static inline uint64_t s1_scalar_hash(int64_t v) {
    if (__builtin_expect(g_s1_bigint_active != 0, 0)) {
        S1BigInt *bi = s1_bi_lookup(v);
        if (bi != NULL) return s1_bi_hash_ptr(bi);
    }
    return s1_mix_u64((uint64_t)v);
}

static inline uint64_t s1_f64_bits_hash(int64_t bits) {
    uint64_t u = (uint64_t)bits;
    uint64_t abs_u = u & 0x7FFFFFFFFFFFFFFFULL;
    if (abs_u == 0ULL) u = 0ULL; /* canonicalize -0.0 == +0.0 */
    else if (abs_u > 0x7FF0000000000000ULL) u = 0x7FF8000000000000ULL;
    return s1_mix_u64(u);
}

static uint64_t s1_val_hash_depth_rc(int64_t v, int depth, int v_rc) {
    while (v != 0 && (v_rc == 1 || (v_rc < 0 && s1_is_live_rt_obj(v)))) {
        const S1RcHdr *h0 = s1_chdr((const void *)(uintptr_t)v);
        if (s1_hdr_kind(h0) == S1_KIND_PAIR && s1_pair_is_tagged_union_shape(h0)) {
            const int64_t *p0 = (const int64_t *)(uintptr_t)v;
            int64_t tag = p0[0];
            int w1 = s1_pair_w1_is_rc(h0, p0);
            if (!w1 && (tag == 0 || s1_tag_is_na_scalar(tag))) {
                return tag == S1_TAG_NA_F64 ? s1_f64_bits_hash(p0[1]) : s1_scalar_hash(p0[1]);
            }
            if (w1 && p0[1] != 0
                && (tag == 0 || s1_tag_matches_rc_obj(tag, s1_chdr((const void *)(uintptr_t)p0[1])))) {
                v = p0[1];
                v_rc = 1;
                continue;
            }
            if (tag == 0 && w1 && p0[1] == 0) return s1_mix_u64(0ULL);
        }
        break;
    }
    if (v_rc == 0) return s1_scalar_hash(v);
    if (v == 0) return s1_mix_u64(0ULL);
    if (v_rc != 1) {
        if (g_s1_bigint_active != 0) {
            S1BigInt *bi = s1_bi_lookup(v);
            if (bi != NULL) return s1_bi_hash_ptr(bi);
        }
        if (!s1_is_live_rt_obj(v)) return s1_mix_u64((uint64_t)v);
    }
    if (depth >= 24) return 0x51DEE951DEE951DEULL;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)v);
    uint32_t kind = s1_hdr_kind(h);
    uint32_t aux = s1_hdr_aux(h);
    if (kind == S1_KIND_STR) {
        if (aux == S1_AUX_RAT) {
            const S1Rat *r = (const S1Rat *)(uintptr_t)v;
            uint64_t hn = s1_scalar_hash(r->num);
            uint64_t hd = s1_scalar_hash(r->den);
            return s1_mix_u64(0x5241540000000001ULL ^ hn ^ s1_mix_u64(hd));
        }
        if (aux == S1_AUX_ISET) {
            const S1ISet *is = (const S1ISet *)(uintptr_t)v;
            uint64_t acc = s1_mix_u64(0x4953455400000001ULL ^ (uint64_t)is->len);
            for (int64_t i = 0; i < is->len * 2; ++i) {
                acc = s1_mix_u64(acc ^ s1_scalar_hash(is->pairs[i]));
            }
            return acc;
        }
        if (aux == S1_AUX_BIGINT) {
            return s1_bi_hash_ptr((const S1BigInt *)(uintptr_t)v);
        }
        const S1Str *s = (const S1Str *)(uintptr_t)v;
        uint64_t acc = 14695981039346656037ULL ^ (uint64_t)s->len;
        const uint8_t *bs = s->bytes;
        int64_t i = 0;
        while (i + 8 <= s->len) {
            uint64_t w = 0ULL;
            memcpy(&w, bs + i, 8u);
            acc = (acc ^ w) * 1099511628211ULL;
            i += 8;
        }
        while (i < s->len) {
            acc = (acc ^ (uint64_t)bs[i]) * 1099511628211ULL;
            i += 1;
        }
        return s1_mix_u64(acc ^ 0x5354520000000001ULL);
    }
    if (kind == S1_KIND_ARR) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)v;
        uint32_t erc = s1_arr_elem_rc(a);
        uint64_t acc = s1_mix_u64(0x4152520000000001ULL ^ (uint64_t)a->len);
        if (!erc && g_s1_bigint_active == 0 && s1_arr_is_flat(a)) {
            const int64_t *dp = a->u.f.data;
            for (int64_t i = 0; i < a->len; ++i) acc = s1_mix_u64(acc ^ s1_mix_u64((uint64_t)dp[i]));
            return acc;
        }
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t el = s1_arr_at(a, i);
            uint64_t eh = erc ? s1_val_hash_depth_rc(el, depth + 1, 1) : s1_scalar_hash(el);
            acc = s1_mix_u64(acc ^ eh);
        }
        return acc;
    }
    if (kind == S1_KIND_PAIR) {
        const int64_t *p = (const int64_t *)(uintptr_t)v;
        int w0_rc = (p[0] != 0) && (aux == S1_PAIR_W0_RC || aux == S1_PAIR_BOTH_RC);
        int w1_rc = (p[1] != 0) && s1_pair_w1_is_rc(h, p);
        uint64_t h0 = w0_rc ? s1_val_hash_depth_rc(p[0], depth + 1, 1) : s1_scalar_hash(p[0]);
        uint64_t h1 = w1_rc ? s1_val_hash_depth_rc(p[1], depth + 1, 1) : s1_scalar_hash(p[1]);
        return s1_mix_u64(0x5041495200000001ULL ^ h0 ^ s1_mix_u64(h1));
    }
    if (kind == S1_KIND_BOX) {
        uint32_t nw = aux;
        uint64_t mask = s1_hdr_hi48(h);
        const int64_t *p = (const int64_t *)(uintptr_t)v;
        uint64_t acc = s1_mix_u64(0x424F580000000001ULL ^ (uint64_t)nw);
        for (uint32_t i = 0u; i < nw; ++i) {
            uint64_t eh = (i < 48u && (((mask >> i) & 1ULL) != 0ULL))
                ? s1_val_hash_depth_rc(p[i], depth + 1, 1)
                : s1_scalar_hash(p[i]);
            acc = s1_mix_u64(acc ^ eh);
        }
        return acc;
    }
    if (kind == S1_KIND_BOX_BIG) {
        size_t nw = (size_t)s1_hdr_hi48(h);
        const int64_t *p = (const int64_t *)(uintptr_t)v;
        const uint64_t *bm = (const uint64_t *)(p + nw);
        uint64_t acc = s1_mix_u64(0x424F584200000001ULL ^ (uint64_t)nw);
        for (size_t i = 0u; i < nw; ++i) {
            int is_rc = ((bm[i >> 6] >> (i & 63u)) & 1ULL) != 0ULL;
            uint64_t eh = is_rc ? s1_val_hash_depth_rc(p[i], depth + 1, 1) : s1_scalar_hash(p[i]);
            acc = s1_mix_u64(acc ^ eh);
        }
        return acc;
    }
    if (kind == S1_KIND_MAP_NODE) {
        const S1MapNode *root = (const S1MapNode *)(uintptr_t)v;
        uint32_t fl = s1_m_flags(root);
        uint64_t acc = s1_mix_u64(0x4D41500000000001ULL ^ (uint64_t)s1_m_sz(root));
        const S1MapNode *stk[72];
        size_t sp = 0u;
        const S1MapNode *cur = root;
        while (cur != NULL || sp > 0u) {
            while (cur != NULL) {
                if (sp >= 72u) return acc;
                stk[sp++] = cur;
                cur = cur->left;
            }
            cur = stk[--sp];
            uint64_t hk = (fl & 1u) ? s1_val_hash_depth_rc(cur->key, depth + 1, 1) : s1_scalar_hash(cur->key);
            uint64_t hv = (fl & 2u) ? s1_val_hash_depth_rc(cur->val, depth + 1, 1) : s1_scalar_hash(cur->val);
            acc = s1_mix_u64(acc ^ hk ^ s1_mix_u64(hv));
            cur = cur->right;
        }
        return acc;
    }
    return s1_mix_u64((uint64_t)kind ^ (uint64_t)v);
}

typedef struct S1MapOneWalk {
    const S1MapNode *cur;
    const S1MapNode **stk;
    size_t top;
    size_t cap;
    uint8_t fl;
    uint8_t heap_self;
    const S1MapNode *inl[64];
} S1MapOneWalk;

static void s1_map_one_walk_init(S1MapOneWalk *w, const S1MapNode *root, uint8_t heap_self) {
    w->cur = root;
    w->stk = w->inl;
    w->top = 0u;
    w->cap = 64u;
    w->fl = (uint8_t)s1_m_flags(root);
    w->heap_self = heap_self;
}

static void s1_map_one_walk_free(S1MapOneWalk *w) {
    if (w->stk != w->inl) free(w->stk);
    if (w->heap_self) free(w);
}

typedef struct S1DescHashFrame {
    uint8_t kind; /* 1=ARR, 2=BOX, 3=MAP, 4=TAG */
    uint8_t flag;
    int64_t child_id;
    size_t idx;
    size_t lim;
    uint64_t acc;
    const void *p;
    const S1RcHdr *h;
    const int64_t *node;
    S1MapOneWalk *walk;
} S1DescHashFrame;

static S1DescHashFrame *s1_dh_push(
    S1DescHashFrame **stk, size_t *sp, size_t *cap, S1DescHashFrame *inl
) {
    if (*sp == *cap) {
        if (*cap > SIZE_MAX / 2u || *cap * 2u > SIZE_MAX / sizeof(S1DescHashFrame)) {
            s1_oom_abort("s1_val_hash_desc");
        }
        size_t ncap = *cap * 2u;
        S1DescHashFrame *ns;
        if (*stk == inl) {
            ns = (S1DescHashFrame *)malloc(ncap * sizeof(S1DescHashFrame));
            if (ns == NULL) s1_oom_abort("s1_val_hash_desc");
            memcpy(ns, inl, *sp * sizeof(S1DescHashFrame));
        } else {
            ns = (S1DescHashFrame *)realloc(*stk, ncap * sizeof(S1DescHashFrame));
            if (ns == NULL) s1_oom_abort("s1_val_hash_desc");
        }
        *stk = ns;
        *cap = ncap;
    }
    return &(*stk)[(*sp)++];
}

static uint64_t s1_val_hash_desc_id_rc(
    int64_t v, const int64_t *desc, int64_t root_id, int init_v_rc
) {
    if (desc == NULL) return init_v_rc == 0 ? s1_scalar_hash(v) : s1_val_hash_depth_rc(v, 0, init_v_rc);
    int64_t n_nodes = desc[0];
    S1DescHashFrame inl_stk[64];
    S1DescHashFrame *stk = inl_stk;
    size_t sp = 0u, cap = 64u;
    S1MapOneWalk inl_walk;
    int inl_walk_used = 0;
    int64_t cv = v, cid = root_id;
    int cv_rc = init_v_rc;
    int have_val = 1;
    int has_res = 0;
    uint64_t cur_h = 0ULL;

    for (;;) {
        if (have_val) {
            have_val = 0;
            if (cid == 1) { cur_h = s1_f64_bits_hash(cv); has_res = 1; continue; }
            if (cid == -2) { cur_h = s1_scalar_hash(cv); has_res = 1; continue; }
            if (cid == -1) {
                cur_h = (cv_rc == 0) ? s1_scalar_hash(cv) : s1_val_hash_depth_rc(cv, 0, cv_rc);
                has_res = 1;
                continue;
            }
            if (cid == 0) {
                cur_h = (cv_rc == 1) ? s1_val_hash_depth_rc(cv, 0, 1) : s1_scalar_hash(cv);
                has_res = 1;
                continue;
            }
            int64_t nidx = cid - 2;
            if (nidx < 0 || nidx >= n_nodes) {
                cur_h = (cv_rc == 0) ? s1_scalar_hash(cv) : s1_val_hash_depth_rc(cv, 0, cv_rc);
                has_res = 1;
                continue;
            }
            int64_t off = desc[1 + nidx];
            int64_t nkind = desc[off];
            if (nkind == 1) {
                if (cv_rc == 0) { cur_h = s1_scalar_hash(cv); has_res = 1; continue; }
                const S1Arr *a = cv != 0 ? (const S1Arr *)(uintptr_t)cv : g_empty_arr_ptr;
                uint64_t base = s1_mix_u64(0x4152520000000001ULL ^ (uint64_t)a->len);
                if (a->len == 0) { cur_h = base; has_res = 1; continue; }
                S1DescHashFrame *f = s1_dh_push(&stk, &sp, &cap, inl_stk);
                f->kind = 1u; f->flag = (uint8_t)s1_arr_elem_rc(a);
                f->child_id = desc[off + 1]; f->idx = 0u; f->lim = (size_t)a->len;
                f->acc = base; f->p = a; f->h = NULL; f->node = NULL; f->walk = NULL;
                continue;
            }
            if (nkind == 2) {
                if (cv_rc == 0) { cur_h = s1_scalar_hash(cv); has_res = 1; continue; }
                if (cv == 0) { cur_h = s1_mix_u64(0x4D41500000000001ULL); has_res = 1; continue; }
                const S1MapNode *root = (const S1MapNode *)(uintptr_t)cv;
                uint64_t base = s1_mix_u64(0x4D41500000000001ULL ^ (uint64_t)s1_m_sz(root));
                S1MapOneWalk *w;
                if (!inl_walk_used) {
                    w = &inl_walk; inl_walk_used = 1; s1_map_one_walk_init(w, root, 0u);
                } else {
                    w = (S1MapOneWalk *)malloc(sizeof(S1MapOneWalk));
                    if (w == NULL) s1_oom_abort("s1_val_hash_desc");
                    s1_map_one_walk_init(w, root, 1u);
                }
                S1DescHashFrame *f = s1_dh_push(&stk, &sp, &cap, inl_stk);
                f->kind = 3u; f->flag = 0u; f->child_id = desc[off + 1];
                f->idx = 0u; f->lim = 0u; f->acc = base;
                f->p = NULL; f->h = NULL; f->node = NULL; f->walk = w;
                continue;
            }
            if (nkind == 3) {
                if (cv_rc == 0 || cv == 0 || (cv_rc < 0 && !s1_is_live_rt_obj(cv))) {
                    cur_h = s1_scalar_hash(cv); has_res = 1; continue;
                }
                const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)cv);
                uint32_t k = s1_hdr_kind(h);
                if (k != S1_KIND_BOX && k != S1_KIND_BOX_BIG && k != S1_KIND_PAIR) {
                    cur_h = s1_val_hash_depth_rc(cv, 0, cv_rc); has_res = 1; continue;
                }
                size_t nw = (k == S1_KIND_PAIR) ? 2u
                          : ((k == S1_KIND_BOX) ? (size_t)s1_hdr_aux(h) : (size_t)s1_hdr_hi48(h));
                uint64_t base = s1_mix_u64(0x424F580000000001ULL ^ (uint64_t)nw);
                if (nw == 0u) { cur_h = base; has_res = 1; continue; }
                S1DescHashFrame *f = s1_dh_push(&stk, &sp, &cap, inl_stk);
                f->kind = 2u; f->flag = 0u; f->child_id = (int64_t)k;
                f->idx = 0u; f->lim = nw; f->acc = base;
                f->p = (const int64_t *)(uintptr_t)cv; f->h = h;
                f->node = desc + off + 1; f->walk = NULL;
                continue;
            }
            if (nkind == 4) {
                int is_p = (cv_rc != 0) && cv != 0 && (cv_rc == 1 || s1_is_live_rt_obj(cv))
                    && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)cv)) == S1_KIND_PAIR;
                const S1RcHdr *h = is_p ? s1_chdr((const void *)(uintptr_t)cv) : NULL;
                const int64_t *p = is_p ? (const int64_t *)(uintptr_t)cv : NULL;
                int64_t tag = is_p ? p[0] : 0;
                int64_t val = is_p ? p[1] : cv;
                int w1 = is_p ? ((val != 0) && s1_pair_w1_is_rc(h, p))
                              : (cv_rc == 0 ? 0 : (cv_rc == 1 ? 1 : (s1_is_live_rt_obj(val) ? 1 : 0)));
                int64_t pid = 0;
                int matched = s1_desc_find_tag(desc, off, tag, &pid);
                int transparent = !is_p
                    || (s1_pair_is_tagged_union_shape(h)
                        && ((!w1 && (tag == 0 || s1_tag_is_na_scalar(tag)))
                            || (w1 && val != 0
                                && (tag == 0 || s1_tag_matches_rc_obj(tag, s1_chdr((const void *)(uintptr_t)val))))));
                if (transparent) {
                    if (matched) {
                        cv = val; cv_rc = w1; cid = pid; have_val = 1;
                        continue;
                    }
                    cur_h = w1 ? s1_val_hash_depth_rc(val, 0, 1)
                               : ((tag == S1_TAG_NA_F64) ? s1_f64_bits_hash(val) : s1_scalar_hash(val));
                    has_res = 1;
                    continue;
                }
                uint64_t h0 = s1_scalar_hash(tag);
                if (matched) {
                    S1DescHashFrame *f = s1_dh_push(&stk, &sp, &cap, inl_stk);
                    f->kind = 4u; f->flag = 0u; f->child_id = 0;
                    f->idx = 0u; f->lim = 0u; f->acc = h0;
                    f->p = NULL; f->h = NULL; f->node = NULL; f->walk = NULL;
                    cv = val; cv_rc = w1; cid = pid; have_val = 1;
                    continue;
                }
                uint64_t h1 = w1 ? s1_val_hash_depth_rc(val, 0, 1) : s1_scalar_hash(val);
                cur_h = s1_mix_u64(0x5041495200000001ULL ^ h0 ^ s1_mix_u64(h1));
                has_res = 1;
                continue;
            }
            cur_h = (cv_rc == 0) ? s1_scalar_hash(cv) : s1_val_hash_depth_rc(cv, 0, cv_rc);
            has_res = 1;
            continue;
        }
        if (sp == 0u) break;
        S1DescHashFrame *f = &stk[sp - 1u];
        if (f->kind == 4u) {
            cur_h = s1_mix_u64(0x5041495200000001ULL ^ f->acc ^ s1_mix_u64(cur_h));
            sp -= 1u;
            has_res = 1;
            continue;
        }
        if (has_res) {
            has_res = 0;
            if (f->kind == 3u) f->acc = s1_mix_u64(f->acc ^ s1_mix_u64(cur_h));
            else f->acc = s1_mix_u64(f->acc ^ cur_h);
        }
        if (f->kind == 1u) {
            const S1Arr *a = (const S1Arr *)f->p;
            while (f->idx < f->lim) {
                int64_t el = s1_arr_at(a, (int64_t)f->idx);
                f->idx += 1u;
                if (f->child_id == 1) {
                    f->acc = s1_mix_u64(f->acc ^ s1_f64_bits_hash(el));
                } else if (f->child_id == -2) {
                    f->acc = s1_mix_u64(f->acc ^ s1_scalar_hash(el));
                } else if (f->child_id == -1) {
                    f->acc = s1_mix_u64(f->acc ^ (f->flag ? s1_val_hash_depth_rc(el, 0, 1) : s1_scalar_hash(el)));
                } else if (f->child_id >= 2) {
                    cv = el; cv_rc = (int)f->flag; cid = f->child_id; have_val = 1; break;
                } else {
                    uint64_t eh = f->flag ? s1_val_hash_depth_rc(el, 0, 1) : s1_scalar_hash(el);
                    f->acc = s1_mix_u64(f->acc ^ eh);
                }
            }
            if (!have_val) { cur_h = f->acc; sp -= 1u; has_res = 1; }
            continue;
        }
        if (f->kind == 2u) {
            const int64_t *p = (const int64_t *)f->p;
            const S1RcHdr *h = f->h;
            size_t nf = (size_t)f->node[0];
            uint32_t bk = (uint32_t)f->child_id;
            while (f->idx < f->lim) {
                size_t i = f->idx++;
                int64_t fid = i < nf ? f->node[1u + i] : 0;
                if (fid >= 2) {
                    cv = p[i];
                    cv_rc = s1_desc_box_slot_rc(bk, h, p, f->lim, i);
                    cid = fid; have_val = 1; break;
                }
                int is_rc = s1_desc_box_slot_rc(bk, h, p, f->lim, i);
                if (fid == 1) {
                    f->acc = s1_mix_u64(f->acc ^ s1_f64_bits_hash(p[i]));
                } else if (fid == -2) {
                    f->acc = s1_mix_u64(f->acc ^ s1_scalar_hash(p[i]));
                } else {
                    uint64_t eh = is_rc ? s1_val_hash_depth_rc(p[i], 0, 1) : s1_scalar_hash(p[i]);
                    f->acc = s1_mix_u64(f->acc ^ eh);
                }
            }
            if (!have_val) { cur_h = f->acc; sp -= 1u; has_res = 1; }
            continue;
        }
        if (f->kind == 3u) {
            S1MapOneWalk *w = f->walk;
            for (;;) {
                while (w->cur != NULL) {
                    s1_map_walk_push(&w->stk, &w->top, &w->cap, w->inl, w->cur);
                    w->cur = w->cur->left;
                }
                if (w->top == 0u) {
                    cur_h = f->acc;
                    if (!w->heap_self) inl_walk_used = 0;
                    s1_map_one_walk_free(w);
                    sp -= 1u;
                    has_res = 1;
                    break;
                }
                const S1MapNode *n = w->stk[--w->top];
                w->cur = n->right;
                uint64_t hk = (w->fl & 1u) ? s1_val_hash_depth_rc(n->key, 0, 1) : s1_scalar_hash(n->key);
                if (f->child_id == 1) {
                    uint64_t hv = s1_f64_bits_hash(n->val);
                    f->acc = s1_mix_u64(f->acc ^ hk ^ s1_mix_u64(hv));
                } else if (f->child_id == -2) {
                    uint64_t hv = s1_scalar_hash(n->val);
                    f->acc = s1_mix_u64(f->acc ^ hk ^ s1_mix_u64(hv));
                } else if (f->child_id == -1) {
                    uint64_t hv = (w->fl & 2u) ? s1_val_hash_depth_rc(n->val, 0, 1) : s1_scalar_hash(n->val);
                    f->acc = s1_mix_u64(f->acc ^ hk ^ s1_mix_u64(hv));
                } else if (f->child_id >= 2) {
                    f->acc ^= hk;
                    cv = n->val; cv_rc = (w->fl & 2u) ? 1 : 0; cid = f->child_id; have_val = 1; break;
                } else {
                    uint64_t hv = (w->fl & 2u) ? s1_val_hash_depth_rc(n->val, 0, 1) : s1_scalar_hash(n->val);
                    f->acc = s1_mix_u64(f->acc ^ hk ^ s1_mix_u64(hv));
                }
            }
            continue;
        }
    }
    for (size_t i = 0u; i < sp; ++i) {
        if (stk[i].kind == 3u && stk[i].walk != NULL) s1_map_one_walk_free(stk[i].walk);
    }
    if (stk != inl_stk) free(stk);
    return cur_h;
}

static uint64_t s1_box_hash_fmask_rc(int64_t v, uint64_t fmask, int v_rc) {
    if (v_rc == 0) return (fmask & 2ULL) ? s1_f64_bits_hash(v) : s1_scalar_hash(v);
    if (v == 0 || (v_rc < 0 && !s1_is_live_rt_obj(v))) return s1_scalar_hash(v);
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)v);
    uint32_t k = s1_hdr_kind(h);
    if (k == S1_KIND_BOX) {
        uint32_t nw = s1_hdr_aux(h);
        uint64_t rc = s1_hdr_hi48(h);
        const int64_t *p = (const int64_t *)(uintptr_t)v;
        uint64_t acc = s1_mix_u64(0x424F580000000001ULL ^ (uint64_t)nw);
        for (uint32_t i = 0u; i < nw; ++i) {
            uint64_t eh = (i < 48u && (((fmask >> i) & 1ULL) != 0ULL))
                ? s1_f64_bits_hash(p[i])
                : ((i < 48u && (((rc >> i) & 1ULL) != 0ULL))
                    ? s1_val_hash_depth_rc(p[i], 0, 1)
                    : s1_scalar_hash(p[i]));
            acc = s1_mix_u64(acc ^ eh);
        }
        return acc;
    }
    if (k == S1_KIND_PAIR) {
        const int64_t *p = (const int64_t *)(uintptr_t)v;
        uint32_t aux = s1_hdr_aux(h);
        int w0_rc = (p[0] != 0) && (aux == S1_PAIR_W0_RC || aux == S1_PAIR_BOTH_RC);
        int w1_rc = (p[1] != 0) && s1_pair_w1_is_rc(h, p);
        if (!w0_rc && !w1_rc && s1_pair_is_tagged_union_shape(h)
            && (p[0] == 0 || s1_tag_is_na_scalar(p[0]))) {
            return ((fmask & 2ULL) || p[0] == S1_TAG_NA_F64) ? s1_f64_bits_hash(p[1]) : s1_scalar_hash(p[1]);
        }
        uint64_t h0 = (fmask & 1ULL) ? s1_f64_bits_hash(p[0])
                    : (w0_rc ? s1_val_hash_depth_rc(p[0], 0, 1) : s1_scalar_hash(p[0]));
        uint64_t h1 = (fmask & 2ULL) ? s1_f64_bits_hash(p[1])
                    : (w1_rc ? s1_val_hash_depth_rc(p[1], 0, 1) : s1_scalar_hash(p[1]));
        return s1_mix_u64(0x5041495200000001ULL ^ h0 ^ s1_mix_u64(h1));
    }
    return s1_val_hash_depth_rc(v, 0, v_rc);
}

static uint64_t s1_elem_hash_typed(int64_t v, int64_t mode, uint32_t auto_rc) {
    if (mode == S1_EQ_MODE_F64) return s1_f64_bits_hash(v);
    if (mode == S1_EQ_MODE_ARR_F64) {
        const S1Arr *a = v != 0 ? (const S1Arr *)(uintptr_t)v : g_empty_arr_ptr;
        uint64_t acc = s1_mix_u64(0x4152520000000001ULL ^ (uint64_t)a->len);
        for (int64_t i = 0; i < a->len; ++i) {
            acc = s1_mix_u64(acc ^ s1_f64_bits_hash(s1_arr_at(a, i)));
        }
        return acc;
    }
    if ((mode & 15LL) == S1_EQ_MODE_BOX_FMASK) {
        return s1_box_hash_fmask_rc(v, (uint64_t)mode >> 4, (int)auto_rc);
    }
    if ((mode & 7LL) == S1_EQ_MODE_DESC_TAG) {
        return s1_val_hash_desc_id_rc(v, (const int64_t *)(uintptr_t)(mode & ~7LL), 2, (int)auto_rc);
    }
    return auto_rc ? s1_val_hash_depth_rc(v, 0, 1) : s1_scalar_hash(v);
}

int64_t s1_val_hash_typed(int64_t v, int64_t mode) {
    uint32_t rc = (mode == S1_EQ_MODE_SCALAR || mode == S1_EQ_MODE_F64) ? 0u : 1u;
    return (int64_t)s1_elem_hash_typed(v, mode, rc);
}

typedef struct S1DedupSlot {
    uint64_t hash; /* 0 = empty; valid hashes map 0 -> 1 */
    int64_t val;
} S1DedupSlot;

int64_t s1_arr_dedup_typed(int64_t arr_ptr, int64_t mode) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t len = a->len;
    if (len <= 0) return s1_arr_empty();
    uint32_t erc = s1_arr_elem_rc(a);
    if (len == 1) {
        int64_t v0 = s1_arr_at(a, 0);
        s1_dup_elem(v0, erc);
        return s1_arr_push_rc(s1_arr_empty(), v0, (int64_t)erc);
    }
    int has_float = (mode == S1_EQ_MODE_F64 || mode == S1_EQ_MODE_ARR_F64
        || (mode & 15LL) == S1_EQ_MODE_BOX_FMASK || (mode & 7LL) == S1_EQ_MODE_DESC_TAG);
    size_t cap = 32u;
    size_t used = 0u;
    S1DedupSlot *tab = (S1DedupSlot *)calloc(cap, sizeof(S1DedupSlot));
    if (tab == NULL) s1_oom_abort("s1_arr_dedup");
    int64_t out = s1_arr_empty();
    int fast_scalar = (!has_float && !erc && g_s1_bigint_active == 0);
    for (int64_t i = 0; i < len; ++i) {
        int64_t v = s1_arr_at(a, i);
        uint64_t h = has_float
            ? s1_elem_hash_typed(v, mode, erc)
            : (fast_scalar ? s1_mix_u64((uint64_t)v)
                           : (erc ? s1_val_hash_depth_rc(v, 0, 1) : s1_scalar_hash(v)));
        if (h == 0ULL) h = 1ULL;
        if ((used + 1u) * 2u >= cap) {
            if (cap > SIZE_MAX / 2u || cap * 2u > SIZE_MAX / sizeof(S1DedupSlot)) {
                free(tab);
                s1_oom_abort("s1_arr_dedup");
            }
            size_t ncap = cap * 2u;
            S1DedupSlot *nt = (S1DedupSlot *)calloc(ncap, sizeof(S1DedupSlot));
            if (nt == NULL) {
                free(tab);
                s1_oom_abort("s1_arr_dedup");
            }
            size_t nmask = ncap - 1u;
            for (size_t k = 0u; k < cap; ++k) {
                if (tab[k].hash != 0ULL) {
                    size_t pos = (size_t)tab[k].hash & nmask;
                    while (nt[pos].hash != 0ULL) pos = (pos + 1u) & nmask;
                    nt[pos] = tab[k];
                }
            }
            free(tab);
            tab = nt;
            cap = ncap;
        }
        size_t mask = cap - 1u;
        size_t pos = (size_t)h & mask;
        int found = 0;
        while (tab[pos].hash != 0ULL) {
            if (tab[pos].hash == h) {
                int eq = has_float
                    ? s1_elem_eq_typed_rc(tab[pos].val, v, mode, (int)erc, (int)erc)
                    : ((tab[pos].val == v && (!erc || !s1_rc_pair_is_f64_nan(v)))
                        || (!fast_scalar && (erc ? (s1_val_eq_rc(tab[pos].val, v, 1, 1) != 0)
                                                 : (s1_scalar_eq(tab[pos].val, v) != 0))));
                if (eq) { found = 1; break; }
            }
            pos = (pos + 1u) & mask;
        }
        if (!found) {
            tab[pos].hash = h;
            tab[pos].val = v;
            used += 1u;
            s1_dup_elem(v, erc);
            out = s1_arr_push_rc(out, v, (int64_t)erc);
        }
    }
    free(tab);
    return out;
}

int64_t s1_arr_dedup(int64_t arr_ptr) {
    return s1_arr_dedup_typed(arr_ptr, S1_EQ_MODE_SCALAR);
}

int64_t s1_arr_delay_n_zero(int64_t arr_ptr, int64_t steps, int64_t zero_val) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 0) return s1_arr_empty();
    steps = s1_idx_clamp_i64(steps);
    if (steps <= 0) {
        s1_rc_dup((int64_t)(uintptr_t)a);
        return (int64_t)(uintptr_t)a;
    }
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t pad = steps < a->len ? steps : a->len;
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < pad; ++i) {
        s1_dup_elem(zero_val, erc);
        out = s1_arr_push_rc(out, zero_val, (int64_t)erc);
    }
    for (int64_t i = 0; i + pad < a->len; ++i) {
        int64_t v = s1_arr_at(a, i);
        s1_dup_elem(v, erc);
        out = s1_arr_push_rc(out, v, (int64_t)erc);
    }
    return out;
}

int64_t s1_arr_delay_n(int64_t arr_ptr, int64_t steps) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (a->len <= 0) return s1_arr_empty();
    steps = s1_idx_clamp_i64(steps);
    if (steps <= 0) {
        s1_rc_dup((int64_t)(uintptr_t)a);
        return (int64_t)(uintptr_t)a;
    }
    uint32_t erc = s1_arr_elem_rc(a);
    int64_t zero_val = 0;
    if (erc) {
        int64_t sample = 0;
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t v = s1_arr_at(a, i);
            if (v != 0) { sample = v; break; }
        }
        if (sample != 0) {
            if (!s1_is_live_rt_obj(sample)) {
                s1_rt_fatal("s1_arr_delay_n", "corrupt RC element in delay");
            }
            const S1RcHdr *sh = s1_chdr((const void *)(uintptr_t)sample);
            uint32_t sk = s1_hdr_kind(sh);
            uint32_t sa = s1_hdr_aux(sh);
            if (sk == S1_KIND_MAP_NODE) {
                zero_val = 0; /* empty Z-set / Map */
            } else if (sk == S1_KIND_STR && sa == 0u) {
                zero_val = s1_str_empty();
            } else if (sk == S1_KIND_STR && sa == S1_AUX_ISET) {
                zero_val = s1_iset_empty();
            } else if (sk == S1_KIND_ARR) {
                zero_val = s1_arr_empty();
            } else {
                s1_rt_fatal("s1_arr_delay_n",
                            "delay requires element type with a defined zero (int, f64, Utf8String, Array, IntervalSet, or ZSet); tuples/structs/unions are not supported");
            }
        }
    }
    return s1_arr_delay_n_zero(arr_ptr, steps, zero_val);
}

int64_t s1_arr_delay(int64_t arr_ptr) {
    return s1_arr_delay_n(arr_ptr, 1);
}

int64_t s1_arr_stream_distinct(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (!s1_arr_is_zset_stream(a)) return s1_arr_dedup(arr_ptr);
    int64_t out = s1_arr_empty();
    int64_t acc = 0;
    int64_t prev_dist = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t d = s1_arr_at(a, i);
        int64_t next_acc = s1_zset_add(acc, d);
        s1_rc_drop(acc);
        acc = next_acc;
        int64_t cur_dist = s1_zset_distinct(acc);
        int64_t neg_prev = s1_zset_negate(prev_dist);
        int64_t delta = s1_zset_add(cur_dist, neg_prev);
        s1_rc_drop(neg_prev);
        s1_rc_drop(prev_dist);
        prev_dist = cur_dist;
        out = s1_arr_push_rc(out, delta, 1);
    }
    s1_rc_drop(acc);
    s1_rc_drop(prev_dist);
    return out;
}

int64_t s1_arr_stream_join(int64_t a_ptr, int64_t b_ptr) {
    if (b_ptr == 0) {
        int64_t r = a_ptr != 0 ? a_ptr : s1_arr_empty();
        s1_rc_dup(r);
        return r;
    }
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    const S1Arr *b = (const S1Arr *)(uintptr_t)b_ptr;
    if (!s1_arr_is_zset_stream(a) || !s1_arr_is_zset_stream(b)) {
        return s1_arr_zip(a_ptr, b_ptr);
    }
    int64_t n = a->len > b->len ? a->len : b->len;
    int64_t out = s1_arr_empty();
    int64_t acc_a = 0;
    int64_t acc_b = 0;
    for (int64_t t = 0; t < n; ++t) {
        int64_t da = t < a->len ? s1_arr_at(a, t) : 0;
        int64_t db = t < b->len ? s1_arr_at(b, t) : 0;
        int64_t next_a = s1_zset_add(acc_a, da);
        int64_t wave_delta = s1_zset_join_wave_altneu(da, acc_b, next_a, db);
        s1_rc_drop(acc_a);
        acc_a = next_a;
        int64_t next_b = s1_zset_add(acc_b, db);
        s1_rc_drop(acc_b);
        acc_b = next_b;
        out = s1_arr_push_rc(out, wave_delta, 1);
    }
    s1_rc_drop(acc_a);
    s1_rc_drop(acc_b);
    return out;
}

static int s1_arr_is_event4_stream(const S1Arr *a) {
    if (a->len <= 0 || !s1_arr_elem_rc(a)) return 0;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t vi = s1_arr_at(a, i);
        if (!s1_is_live_heap_obj(vi)) return 0;
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)vi);
        if (s1_hdr_kind(h) != S1_KIND_BOX || s1_hdr_aux(h) != 4u) return 0;
        /* Slot 0 (timestamp) and slot 3 (weight) must be non-RC integer words (not text/box/etc.). */
        if ((s1_hdr_hi48(h) & 9ULL) != 0ULL) return 0;
    }
    return 1;
}

static int64_t s1_zset_insert_kv_pair_rc(
    int64_t z_ptr, int64_t k, int64_t v, int64_t w, int k_rc, int v_rc
);

typedef struct S1WinBucket {
    int64_t start;
    int64_t end;
    int64_t zset;
} S1WinBucket;

typedef struct S1WinTable {
    S1WinBucket *items;
    size_t len;
    size_t cap;
    size_t *ht;    /* open-addressing table storing (index + 1), 0 = empty */
    size_t ht_cap; /* power of 2 */
} S1WinTable;

static inline uint64_t s1_win_scalar_hash64(int64_t v) {
    if (__builtin_expect(!s1_is_bi(v), 1)) return (uint64_t)v;
    S1BigInt *bi = s1_bi_lookup(v);
    if (bi == NULL) return (uint64_t)v;
    int64_t iv = 0;
    if (s1_bi_fits_i64(bi, &iv)) return (uint64_t)iv;
    uint64_t h = (uint64_t)(uint32_t)bi->sign * 0x9e3779b97f4a7c15ULL ^ (uint64_t)bi->len;
    for (uint32_t i = 0u; i < bi->len; ++i) {
        h ^= (uint64_t)bi->limbs[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

static inline size_t s1_win_hash(int64_t start, int64_t end) {
    uint64_t hs = s1_win_scalar_hash64(start);
    uint64_t he = s1_win_scalar_hash64(end);
    uint64_t x = hs ^ ((he << 13) | (he >> 51));
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return (size_t)x;
}

static inline int s1_win_bucket_less(const S1WinBucket *a, const S1WinBucket *b) {
    if (__builtin_expect(g_s1_bigint_active == 0, 1)) {
        return (a->start < b->start) || (a->start == b->start && a->end < b->end);
    }
    int c = s1_scalar_cmp(a->start, b->start);
    return c < 0 || (c == 0 && s1_scalar_cmp(a->end, b->end) < 0);
}

static void s1_win_sift_down(S1WinBucket *a, size_t root, size_t end) {
    while (root * 2u + 1u < end) {
        size_t child = root * 2u + 1u;
        if (child + 1u < end && s1_win_bucket_less(&a[child], &a[child + 1u])) child += 1u;
        if (s1_win_bucket_less(&a[root], &a[child])) {
            S1WinBucket tmp = a[root];
            a[root] = a[child];
            a[child] = tmp;
            root = child;
        } else {
            break;
        }
    }
}

static void s1_win_buckets_sort(S1WinBucket *a, size_t n) {
    if (n <= 1u) return;
    for (size_t i = n / 2u; i > 0u; --i) s1_win_sift_down(a, i - 1u, n);
    for (size_t end = n; end > 1u; --end) {
        S1WinBucket tmp = a[0];
        a[0] = a[end - 1u];
        a[end - 1u] = tmp;
        s1_win_sift_down(a, 0u, end - 1u);
    }
}

static void s1_win_table_rehash(S1WinTable *t, size_t ncap) {
    if (ncap == 0u || (ncap & (ncap - 1u)) != 0u || ncap > SIZE_MAX / sizeof(size_t)) {
        s1_oom_abort("s1_win_table_rehash");
    }
    size_t *nht = (size_t *)calloc(ncap, sizeof(size_t));
    if (nht == NULL) s1_oom_abort("s1_win_table_rehash");
    size_t mask = ncap - 1u;
    for (size_t i = 0u; i < t->len; ++i) {
        size_t h = s1_win_hash(t->items[i].start, t->items[i].end) & mask;
        while (nht[h] != 0u) h = (h + 1u) & mask;
        nht[h] = i + 1u;
    }
    free(t->ht);
    t->ht = nht;
    t->ht_cap = ncap;
}

static void s1_window_bucket_add_rc(
    S1WinTable *t,
    int64_t bstart,
    int64_t bend,
    int64_t k,
    int64_t v,
    int64_t w,
    int k_rc,
    int v_rc
) {
    if (t->ht_cap == 0u) {
        s1_win_table_rehash(t, 32u);
    } else if ((t->len + 1u) * 2u >= t->ht_cap) {
        if (t->ht_cap > SIZE_MAX / 2u) s1_oom_abort("s1_window_bucket_add");
        s1_win_table_rehash(t, t->ht_cap * 2u);
    }
    size_t mask = t->ht_cap - 1u;
    size_t h = s1_win_hash(bstart, bend) & mask;
    size_t idx = (size_t)-1;
    while (t->ht[h] != 0u) {
        size_t cand = t->ht[h] - 1u;
        int eq = (__builtin_expect(g_s1_bigint_active == 0, 1))
            ? (t->items[cand].start == bstart && t->items[cand].end == bend)
            : (s1_scalar_eq(t->items[cand].start, bstart) && s1_scalar_eq(t->items[cand].end, bend));
        if (eq) { idx = cand; break; }
        h = (h + 1u) & mask;
    }
    if (idx == (size_t)-1) {
        if (t->len == t->cap) {
            size_t ncap = (t->cap == 0u) ? 16u : (t->cap * 2u);
            if (ncap < t->cap || ncap > SIZE_MAX / sizeof(S1WinBucket)) s1_oom_abort("s1_window_bucket_add");
            S1WinBucket *ni = (S1WinBucket *)realloc(t->items, ncap * sizeof(S1WinBucket));
            if (ni == NULL) s1_oom_abort("s1_window_bucket_add");
            t->items = ni;
            t->cap = ncap;
        }
        idx = t->len++;
        s1_int_dup(bstart);
        s1_int_dup(bend);
        t->items[idx].start = bstart;
        t->items[idx].end = bend;
        t->items[idx].zset = 0;
        t->ht[h] = idx + 1u;
    }
    int64_t next = s1_zset_insert_kv_pair_rc(t->items[idx].zset, k, v, w, k_rc, v_rc);
    s1_rc_drop(t->items[idx].zset);
    t->items[idx].zset = next;
}

static int64_t s1_window_buckets_finish(S1WinTable *t) {
    free(t->ht);
    t->ht = NULL;
    t->ht_cap = 0u;
    s1_win_buckets_sort(t->items, t->len);
    int64_t out = s1_arr_empty();
    for (size_t i = 0u; i < t->len; ++i) {
        if (t->items[i].zset == 0) {
            s1_int_drop(t->items[i].start);
            s1_int_drop(t->items[i].end);
            continue;
        }
        int64_t tup = s1_box_alloc(3, 1LL << 2);
        int64_t *ws = (int64_t *)(uintptr_t)tup;
        ws[0] = t->items[i].start;
        ws[1] = t->items[i].end;
        ws[2] = t->items[i].zset;
        out = s1_arr_push_rc(out, tup, 1);
    }
    free(t->items);
    t->items = NULL;
    t->len = 0u;
    t->cap = 0u;
    return out;
}

/* Overflow-free floor-modulo distance `d = ts - floor(ts / step) * step` in [0, step - 1] for step > 0. */
static inline uint64_t s1_win_floor_rem_u64(int64_t ts, int64_t step) {
    int64_t r = ts % step;
    return (r >= 0) ? (uint64_t)r : ((uint64_t)step - (uint64_t)(0ULL - (uint64_t)r));
}

static inline int64_t s1_win_clamp_i64(s1_i128 v) {
    if (v < (s1_i128)INT64_MIN) return INT64_MIN;
    if (v > (s1_i128)INT64_MAX) return INT64_MAX;
    return (int64_t)v;
}

/* Overflow-free __int128 window bounds `[clamp(ts - d), clamp(ts - d + wsize)]` for `0 <= d < wsize`.
 * Returns the exact unclamped mathematical end `ts - d + wsize` so watermark comparisons at INT64_MAX
 * do not spuriously drop events in the active terminal window. */
static inline s1_i128 s1_win_bounds_clipped(
    int64_t ts,
    int64_t wsize,
    uint64_t d,
    int64_t *out_start,
    int64_t *out_end
) {
    s1_i128 bstart_exact = (s1_i128)ts - (s1_i128)d;
    s1_i128 bend_exact = bstart_exact + (s1_i128)wsize;
    *out_start = s1_win_clamp_i64(bstart_exact);
    *out_end = s1_win_clamp_i64(bend_exact);
    return bend_exact;
}

/* Exact BigInt floor remainder `d = ts - floor(ts / step) * step` in [0, step - 1] (returns OWNED int/BigInt). */
static int64_t s1_win_floor_rem_bi(int64_t ts, int64_t step) {
    int64_t r = s1_int_mod_slow(ts, step);
    if (s1_scalar_cmp(r, 0) < 0) {
        int64_t r2 = s1_int_add_slow(r, step);
        s1_int_drop(r);
        r = r2;
    }
    return r;
}

int64_t s1_arr_window_late(int64_t arr_ptr, int64_t wsize, int64_t lateness) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t wsize_c = s1_idx_clamp_i64(wsize);
    if (wsize_c <= 0 || a->len <= 0) {
        return s1_arr_empty();
    }
    if (s1_arr_is_event4_stream(a)) {
        S1WinTable tab = { NULL, 0u, 0u, NULL, 0u };
        int64_t max_ts = INT64_MIN;
        int has_max = 0;
        int any_bi = s1_is_bi(wsize) || s1_is_bi(lateness);
        if (!any_bi && g_s1_bigint_active != 0) {
            for (int64_t i = 0; i < a->len; ++i) {
                int64_t ev = s1_arr_at(a, i);
                if (s1_is_live_heap_obj(ev) && s1_is_bi(((const int64_t *)(uintptr_t)ev)[0])) {
                    any_bi = 1;
                    break;
                }
            }
        }
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t ev = s1_arr_at(a, i);
            if (!s1_is_live_heap_obj(ev)) continue;
            const int64_t *ws = (const int64_t *)(uintptr_t)ev;
            int64_t ts = ws[0];
            if (!any_bi) {
                uint64_t d = s1_win_floor_rem_u64(ts, wsize);
                int64_t bstart = 0, bend = 0;
                s1_i128 bend_exact = s1_win_bounds_clipped(ts, wsize, d, &bstart, &bend);
                if (has_max && lateness >= 0) {
                    s1_i128 wm = (s1_i128)max_ts - (s1_i128)lateness;
                    if (bend_exact <= wm) continue;
                }
                if (!has_max || ts > max_ts) { max_ts = ts; has_max = 1; }
                if (s1_scalar_cmp(ws[3], 0) == 0) continue;
                const S1RcHdr *eh = s1_chdr((const void *)(uintptr_t)ev);
                int k_rc = s1_box_slot_is_rc(eh, ws, 1u);
                int v_rc = s1_box_slot_is_rc(eh, ws, 2u);
                s1_window_bucket_add_rc(&tab, bstart, bend, ws[1], ws[2], ws[3], k_rc, v_rc);
            } else {
                int64_t d = s1_win_floor_rem_bi(ts, wsize);
                int64_t bstart = s1_int_sub_slow(ts, d);
                s1_int_drop(d);
                int64_t bend = s1_int_add_slow(bstart, wsize);
                if (has_max && s1_scalar_cmp(lateness, 0) >= 0) {
                    int64_t wm = s1_int_sub_slow(max_ts, lateness);
                    int late = (s1_scalar_cmp(bend, wm) <= 0);
                    s1_int_drop(wm);
                    if (late) {
                        s1_int_drop(bstart);
                        s1_int_drop(bend);
                        continue;
                    }
                }
                if (!has_max || s1_scalar_cmp(ts, max_ts) > 0) {
                    if (has_max) s1_int_drop(max_ts);
                    s1_int_dup(ts);
                    max_ts = ts;
                    has_max = 1;
                }
                if (s1_scalar_cmp(ws[3], 0) != 0) {
                    const S1RcHdr *eh = s1_chdr((const void *)(uintptr_t)ev);
                    int k_rc = s1_box_slot_is_rc(eh, ws, 1u);
                    int v_rc = s1_box_slot_is_rc(eh, ws, 2u);
                    s1_window_bucket_add_rc(&tab, bstart, bend, ws[1], ws[2], ws[3], k_rc, v_rc);
                }
                s1_int_drop(bstart);
                s1_int_drop(bend);
            }
        }
        if (any_bi && has_max) s1_int_drop(max_ts);
        return s1_window_buckets_finish(&tab);
    }
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i < a->len; ) {
        int64_t hi = (wsize_c > a->len - i) ? a->len : (i + wsize_c);
        out = s1_arr_push_rc(out, s1_arr_slice(arr_ptr, i, hi), 1);
        if (wsize_c >= a->len - i) break;
        i += wsize_c;
    }
    return out;
}

int64_t s1_arr_window(int64_t arr_ptr, int64_t wsize) {
    return s1_arr_window_late(arr_ptr, wsize, 0);
}

int64_t s1_arr_sliding_window_step(int64_t arr_ptr, int64_t wsize, int64_t slide) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t wsize_c = s1_idx_clamp_i64(wsize);
    int64_t slide_c = s1_idx_clamp_i64(slide);
    if (wsize_c <= 0 || slide_c <= 0 || a->len <= 0) {
        return s1_arr_empty();
    }
    if (s1_arr_is_event4_stream(a)) {
        S1WinTable tab = { NULL, 0u, 0u, NULL, 0u };
        int any_bi = s1_is_bi(wsize) || s1_is_bi(slide);
        if (!any_bi && g_s1_bigint_active != 0) {
            for (int64_t i = 0; i < a->len; ++i) {
                int64_t ev = s1_arr_at(a, i);
                if (s1_is_live_heap_obj(ev) && s1_is_bi(((const int64_t *)(uintptr_t)ev)[0])) {
                    any_bi = 1;
                    break;
                }
            }
        }
        uint64_t uw = (uint64_t)wsize_c;
        uint64_t us = (uint64_t)slide_c;
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t ev = s1_arr_at(a, i);
            if (!s1_is_live_heap_obj(ev)) continue;
            const int64_t *ws = (const int64_t *)(uintptr_t)ev;
            if (s1_scalar_cmp(ws[3], 0) == 0) continue;
            const S1RcHdr *eh = s1_chdr((const void *)(uintptr_t)ev);
            int k_rc = s1_box_slot_is_rc(eh, ws, 1u);
            int v_rc = s1_box_slot_is_rc(eh, ws, 2u);
            int64_t ts = ws[0];
            if (!any_bi) {
                uint64_t d = s1_win_floor_rem_u64(ts, slide);
                while (d < uw) {
                    int64_t bstart = 0, bend = 0;
                    s1_win_bounds_clipped(ts, wsize, d, &bstart, &bend);
                    s1_window_bucket_add_rc(&tab, bstart, bend, ws[1], ws[2], ws[3], k_rc, v_rc);
                    if ((uw - 1u) - d < us) break;
                    d += us;
                }
            } else {
                int64_t d = s1_win_floor_rem_bi(ts, slide);
                while (s1_scalar_cmp(d, wsize) < 0) {
                    int64_t bstart = s1_int_sub_slow(ts, d);
                    int64_t bend = s1_int_add_slow(bstart, wsize);
                    s1_window_bucket_add_rc(&tab, bstart, bend, ws[1], ws[2], ws[3], k_rc, v_rc);
                    s1_int_drop(bstart);
                    s1_int_drop(bend);
                    int64_t nd = s1_int_add_slow(d, slide);
                    s1_int_drop(d);
                    d = nd;
                }
                s1_int_drop(d);
            }
        }
        return s1_window_buckets_finish(&tab);
    }
    if (wsize_c > a->len) return s1_arr_empty();
    int64_t out = s1_arr_empty();
    for (int64_t i = 0; i <= a->len - wsize_c; ) {
        out = s1_arr_push_rc(out, s1_arr_slice(arr_ptr, i, i + wsize_c), 1);
        if (slide_c > (a->len - wsize_c) - i) break;
        i += slide_c;
    }
    return out;
}

int64_t s1_arr_sliding_window(int64_t arr_ptr, int64_t wsize) {
    return s1_arr_sliding_window_step(arr_ptr, wsize, 1);
}

int64_t s1_wave_advance(int64_t arr_ptr) {
    if (arr_ptr == 0) return s1_arr_empty();
    if (s1_is_live_rt_obj(arr_ptr)) s1_rc_dup(arr_ptr);
    return arr_ptr;
}

S1Word s1_wave_advance_checked(int64_t arr_ptr, int64_t op, int64_t param, int64_t inv_tag) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    if (op == 0) {
        if (arr_ptr != 0) s1_rc_dup(arr_ptr);
        int64_t base = arr_ptr != 0 ? arr_ptr : s1_arr_empty();
        s1_int_dup(param);
        int64_t out = s1_arr_push_rc(base, param, 0);
        S1Word w = {0, out};
        return w;
    }
    if (op == 1) {
        if (a->len <= 1) {
            S1Word w = {inv_tag, 0};
            return w;
        }
        int64_t out = s1_arr_slice(arr_ptr, 0, a->len - 1);
        S1Word w = {0, out};
        return w;
    }
    if (op == 2) {
        if (a->len <= 0) {
            S1Word w = {inv_tag, 0};
            return w;
        }
        int64_t last_v = s1_int_add_slow(s1_arr_at(a, a->len - 1), param);
        int64_t out = s1_arr_empty();
        for (int64_t i = 0; i < a->len - 1; ++i) {
            int64_t v = s1_arr_at(a, i);
            s1_int_dup(v);
            out = s1_arr_push_rc(out, v, 0);
        }
        out = s1_arr_push_rc(out, last_v, 0);
        S1Word w = {0, out};
        return w;
    }
    S1Word w = {inv_tag, 0};
    return w;
}

int64_t s1_wave_validate_graph(int64_t graph_ptr) {
    return (graph_ptr == 0 || s1_is_live_rt_obj(graph_ptr)) ? 1 : 0;
}

/* Check that in the subgraph G_lv (vertices with scopes[i] >= lv, edges within G_lv except
 * delay edges op==1 at scope lv with positive delay at lv), NO vertex with scopes[v] == lv
 * participates in any directed cycle (including self-loops). Iterative Tarjan SCC in O(V + E). */
static int s1_wave_check_acyclic_level(int64_t n, const int64_t *scopes, const S1Arr *edges, int64_t level) {
    int64_t m = edges->len;
    int64_t *head = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *to = m > 0 ? (int64_t *)malloc((size_t)m * sizeof(int64_t)) : NULL;
    int64_t *nxt = m > 0 ? (int64_t *)malloc((size_t)m * sizeof(int64_t)) : NULL;
    int64_t *disc = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *low = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *tarj = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    uint8_t *on_stk = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));
    int64_t *dfs_u = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *dfs_e = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (!head || (m > 0 && (!to || !nxt)) || !disc || !low || !tarj || !on_stk || !dfs_u || !dfs_e) {
        free(head); free(to); free(nxt); free(disc); free(low); free(tarj); free(on_stk); free(dfs_u); free(dfs_e);
        s1_oom_abort("s1_wave_validate_graph_checked");
    }
    for (int64_t i = 0; i < n; ++i) { head[i] = -1; disc[i] = 0; low[i] = 0; }
    int64_t ec = 0;
    int ok = 1;
    for (int64_t e = 0; e < m; ++e) {
        const int64_t *t = (const int64_t *)(uintptr_t)s1_arr_at(edges, e);
        int64_t u = t[0], v = t[1], op = t[2], d_in = t[3], d_out = t[4];
        if (scopes[u] < level || scopes[v] < level) continue;
        int64_t d = (level == 0) ? d_out : d_in;
        if (op == 1 && scopes[u] == level && scopes[v] == level && d > 0) continue;
        if (u == v && scopes[u] == level) { ok = 0; break; }
        to[ec] = v;
        nxt[ec] = head[u];
        head[u] = ec++;
    }
    int64_t timer = 0, tsp = 0;
    for (int64_t start = 0; start < n && ok; ++start) {
        if (scopes[start] < level || disc[start] != 0) continue;
        int64_t dsp = 0;
        disc[start] = low[start] = ++timer;
        tarj[tsp++] = start;
        on_stk[start] = 1u;
        dfs_u[dsp] = start;
        dfs_e[dsp] = head[start];
        dsp++;
        while (dsp > 0 && ok) {
            int64_t u = dfs_u[dsp - 1];
            int64_t ei = dfs_e[dsp - 1];
            if (ei != -1) {
                dfs_e[dsp - 1] = nxt[ei];
                int64_t v = to[ei];
                if (disc[v] == 0) {
                    disc[v] = low[v] = ++timer;
                    tarj[tsp++] = v;
                    on_stk[v] = 1u;
                    dfs_u[dsp] = v;
                    dfs_e[dsp] = head[v];
                    dsp++;
                } else if (on_stk[v]) {
                    if (disc[v] < low[u]) low[u] = disc[v];
                }
            } else {
                dsp--;
                if (dsp > 0) {
                    int64_t p = dfs_u[dsp - 1];
                    if (low[u] < low[p]) low[p] = low[u];
                }
                if (low[u] == disc[u]) {
                    int64_t sz = 0;
                    int has_lv = 0;
                    for (;;) {
                        int64_t w = tarj[--tsp];
                        on_stk[w] = 0u;
                        sz++;
                        if (scopes[w] == level) has_lv = 1;
                        if (w == u) break;
                    }
                    if (sz > 1 && has_lv) { ok = 0; break; }
                }
            }
        }
    }
    free(head); free(to); free(nxt); free(disc); free(low); free(tarj); free(on_stk); free(dfs_u); free(dfs_e);
    return ok;
}

S1Word s1_wave_validate_graph_checked(int64_t scopes_ptr, int64_t edges_ptr, int64_t inv_tag) {
    const S1Arr *sa = scopes_ptr != 0 ? (const S1Arr *)(uintptr_t)scopes_ptr : g_empty_arr_ptr;
    const S1Arr *ea = edges_ptr != 0 ? (const S1Arr *)(uintptr_t)edges_ptr : g_empty_arr_ptr;
    int64_t n = sa->len;
    if (n == 0) {
        if (ea->len > 0) { S1Word w = {inv_tag, 0}; return w; }
        S1Word w = {0, 1};
        return w;
    }
    int64_t *scopes = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *levels = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    if (!scopes || !levels) { free(scopes); free(levels); s1_oom_abort("s1_wave_validate_graph_checked"); }
    for (int64_t i = 0; i < n; ++i) {
        int64_t sc = s1_arr_at(sa, i);
        if (s1_is_bi(sc) || sc < 0) {
            free(scopes); free(levels);
            S1Word w = {inv_tag, 0};
            return w;
        }
        scopes[i] = sc;
        levels[i] = sc;
    }
    /* Validate edge endpoints, op codes, non-negative delays, and scope transition rules. */
    for (int64_t e = 0; e < ea->len; ++e) {
        int64_t ep = s1_arr_at(ea, e);
        if (!s1_is_live_heap_obj(ep)) {
            free(scopes); free(levels);
            S1Word w = {inv_tag, 0};
            return w;
        }
        const S1RcHdr *eh = s1_chdr((const void *)(uintptr_t)ep);
        if (s1_hdr_kind(eh) != S1_KIND_BOX || s1_hdr_aux(eh) < 5u) {
            free(scopes); free(levels);
            S1Word w = {inv_tag, 0};
            return w;
        }
        const int64_t *t = (const int64_t *)(uintptr_t)ep;
        int64_t u = t[0], v = t[1], op = t[2], d_in = t[3], d_out = t[4];
        if (s1_is_bi(u) || s1_is_bi(v) || s1_is_bi(op) || s1_is_bi(d_in) || s1_is_bi(d_out)
            || u < 0 || u >= n || v < 0 || v >= n || d_in < 0 || d_out < 0) {
            free(scopes); free(levels);
            S1Word w = {inv_tag, 0};
            return w;
        }
        int64_t su = scopes[u], sv = scopes[v];
        int edge_ok = 0;
        if (op == 0 || op == 1) edge_ok = (su == sv);
        else if (op == 2) edge_ok = (sv == su + 1);
        else if (op == 3) edge_ok = (sv == su - 1);
        if (!edge_ok) {
            free(scopes); free(levels);
            S1Word w = {inv_tag, 0};
            return w;
        }
    }
    /* Sort and deduplicate distinct scope values: O(n log n), immune to huge scope DoS. */
    for (int64_t gap = n >> 1; gap > 0; gap >>= 1) {
        for (int64_t i = gap; i < n; ++i) {
            int64_t v = levels[i], j = i;
            while (j >= gap && levels[j - gap] > v) { levels[j] = levels[j - gap]; j -= gap; }
            levels[j] = v;
        }
    }
    int64_t nlv = 0;
    for (int64_t i = 0; i < n; ++i) {
        if (nlv == 0 || levels[i] != levels[nlv - 1]) levels[nlv++] = levels[i];
    }
    int ok = 1;
    for (int64_t i = 0; i < nlv && ok; ++i) {
        if (!s1_wave_check_acyclic_level(n, scopes, ea, levels[i])) ok = 0;
    }
    free(scopes);
    free(levels);
    if (!ok) { S1Word w = {inv_tag, 0}; return w; }
    S1Word w = {0, 1};
    return w;
}

int64_t s1_zset_insert(int64_t z_ptr, int64_t k, int64_t w);
int64_t s1_zset_add(int64_t a_ptr, int64_t b_ptr);

static int64_t s1_zset_kkind(int64_t z_ptr, int64_t sample_k) {
    if (z_ptr != 0) {
        const S1MapNode *n = (const S1MapNode *)(uintptr_t)z_ptr;
        uint32_t fl = s1_m_flags(n);
        if ((fl & 1u) == 0u) return 0;
        if (s1_is_live_rt_obj(n->key)) {
            const S1RcHdr *kh = s1_chdr((const void *)(uintptr_t)n->key);
            if (s1_hdr_kind(kh) == S1_KIND_BOX && s1_hdr_aux(kh) == 2u) return 2;
            if (s1_hdr_kind(kh) == S1_KIND_STR && s1_hdr_aux(kh) == 0u) return 1;
            return -1;
        }
        return 1;
    }
    if (s1_is_live_rt_obj(sample_k)) {
        const S1RcHdr *kh = s1_chdr((const void *)(uintptr_t)sample_k);
        if (s1_hdr_kind(kh) == S1_KIND_BOX && s1_hdr_aux(kh) == 2u) return 2;
        if (s1_hdr_kind(kh) == S1_KIND_STR && s1_hdr_aux(kh) == 0u) return 1;
        return -1;
    }
    return 0;
}

static void s1_zset_kv_rc_flags(int64_t z_ptr, int64_t kkind, int *out_krc, int *out_vrc) {
    *out_krc = 0;
    *out_vrc = 0;
    if (z_ptr == 0) return;
    const S1MapNode *n = (const S1MapNode *)(uintptr_t)z_ptr;
    if (kkind == 1 || kkind == -1) {
        *out_krc = 1;
        return;
    }
    if (kkind == 2 && s1_is_heap_ptr(n->key)) {
        const S1RcHdr *kh = s1_chdr((const void *)(uintptr_t)n->key);
        if (s1_hdr_kind(kh) == S1_KIND_BOX) {
            uint64_t m = s1_hdr_hi48(kh);
            *out_krc = (m & 1ULL) != 0ULL ? 1 : 0;
            *out_vrc = (m & 2ULL) != 0ULL ? 1 : 0;
        }
    }
}

static inline int s1_zset_weight_is_pos(int64_t w) {
    if (__builtin_expect(!s1_is_bi(w), 1)) return w > 0;
    return s1_int_cmp_slow(w, 0, 15) != 0; /* CC_G */
}

static int64_t s1_zset_make_kv_rc(int64_t k, int64_t v, int k_rc, int v_rc) {
    int64_t mask = (k_rc ? 1LL : 0LL) | (v_rc ? 2LL : 0LL);
    int64_t kp = s1_box_alloc(2, mask);
    int64_t *ws = (int64_t *)(uintptr_t)kp;
    s1_dup_elem(k, k_rc ? 1u : 0u);
    s1_dup_elem(v, v_rc ? 1u : 0u);
    ws[0] = k;
    ws[1] = v;
    return kp;
}

static void s1_zset_unpack_kv(int64_t key, int64_t kkind, int64_t *out_k, int64_t *out_v) {
    if (kkind == 2 && s1_is_heap_ptr(key)) {
        const int64_t *ws = (const int64_t *)(uintptr_t)key;
        *out_k = ws[0];
        *out_v = ws[1];
    } else {
        *out_k = key;
        *out_v = 0;
    }
}

static int64_t s1_zset_insert_kv_pair_rc(
    int64_t z_ptr, int64_t k, int64_t v, int64_t w, int k_rc, int v_rc
) {
    int64_t kp = s1_zset_make_kv_rc(k, v, k_rc, v_rc);
    int64_t out = s1_zset_insert(z_ptr, kp, w);
    s1_rc_drop(kp);
    return out;
}

static int64_t s1_zset_insert_rc(int64_t z_ptr, int64_t k, int64_t w, int k_is_rc);

int64_t s1_zset_from_arr(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t m = 0;
    if (!s1_arr_elem_rc(a)) return m;
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t item = s1_arr_at(a, i);
        if (item != 0) {
            const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)item);
            uint32_t k = s1_hdr_kind(h);
            const int64_t *ws = (const int64_t *)(uintptr_t)item;
            if (k == S1_KIND_BOX && s1_hdr_aux(h) >= 3u) {
                int k_rc = s1_box_slot_is_rc(h, ws, 0u);
                int v_rc = s1_box_slot_is_rc(h, ws, 1u);
                int64_t next = s1_zset_insert_kv_pair_rc(m, ws[0], ws[1], ws[2], k_rc, v_rc);
                s1_rc_drop(m);
                m = next;
            } else if (k == S1_KIND_PAIR || (k == S1_KIND_BOX && s1_hdr_aux(h) == 2u)) {
                int k_rc = (k == S1_KIND_PAIR)
                    ? (s1_hdr_aux(h) == S1_PAIR_W0_RC || s1_hdr_aux(h) == S1_PAIR_BOTH_RC)
                    : s1_box_slot_is_rc(h, ws, 0u);
                int64_t next = s1_zset_insert_rc(m, ws[0], ws[1], k_rc);
                s1_rc_drop(m);
                m = next;
            }
        }
    }
    return m;
}

static void s1_nf_collect_pairs(
    const S1MapNode *n,
    int64_t kkind,
    int64_t **ks,
    int64_t **vs,
    int64_t *len,
    int64_t *cap
) {
    if (!n) return;
    s1_nf_collect_pairs(n->left, kkind, ks, vs, len, cap);
    if (s1_zset_weight_is_pos(n->val)) {
        if (*len == *cap) {
            int64_t ncap = (*cap == 0) ? 16 : (*cap * 2);
            if (ncap <= *cap || (uint64_t)ncap > SIZE_MAX / sizeof(int64_t)) {
                s1_oom_abort("s1_zset_collect_kv");
            }
            int64_t *nk = (int64_t *)realloc(*ks, (size_t)ncap * sizeof(int64_t));
            int64_t *nv = (int64_t *)realloc(*vs, (size_t)ncap * sizeof(int64_t));
            if (nk == NULL || nv == NULL) s1_oom_abort("s1_zset_collect_kv");
            *ks = nk;
            *vs = nv;
            *cap = ncap;
        }
        int64_t k = 0, v = 0;
        s1_zset_unpack_kv(n->key, kkind, &k, &v);
        (*ks)[*len] = k;
        (*vs)[*len] = v;
        (*len)++;
    }
    s1_nf_collect_pairs(n->right, kkind, ks, vs, len, cap);
}

S1Word s1_nested_fix_checked(int64_t edges_ptr, int64_t seeds_ptr, int64_t fuel, int64_t bnd_tag) {
    if (fuel <= 0) { S1Word w = {bnd_tag, 0}; return w; }
    const S1Arr *seeds = seeds_ptr != 0 ? (const S1Arr *)(uintptr_t)seeds_ptr : g_empty_arr_ptr;
    const S1Arr *edge_waves = NULL;
    int64_t *eu = NULL, *ev = NULL, elen = 0, ecap = 0;
    int edge_krc = 0, edge_vrc = 0;
    if (edges_ptr != 0 && s1_is_live_rt_obj(edges_ptr)) {
        uint32_t ek = s1_hdr_kind(s1_chdr((const void *)(uintptr_t)edges_ptr));
        if (ek == S1_KIND_ARR) {
            edge_waves = (const S1Arr *)(uintptr_t)edges_ptr;
        } else if (ek == S1_KIND_MAP_NODE) {
            int64_t ekk = s1_zset_kkind(edges_ptr, 0);
            s1_zset_kv_rc_flags(edges_ptr, ekk, &edge_krc, &edge_vrc);
            s1_nf_collect_pairs(
                (const S1MapNode *)(uintptr_t)edges_ptr, ekk, &eu, &ev, &elen, &ecap
            );
        }
    }
    int64_t epochs = seeds->len;
    if (edge_waves != NULL && edge_waves->len > epochs) epochs = edge_waves->len;
    int64_t out = s1_arr_empty();
    int64_t acc_seeds = 0;
    int64_t acc_edges = 0;
    for (int64_t t = 0; t < epochs; ++t) {
        if (t < seeds->len) {
            int64_t delta = s1_arr_at(seeds, t);
            int64_t next_seeds = s1_zset_add(acc_seeds, delta);
            s1_rc_drop(acc_seeds);
            acc_seeds = next_seeds;
        }
        int cur_ekrc = edge_krc, cur_evrc = edge_vrc;
        if (edge_waves != NULL) {
            if (t < edge_waves->len) {
                int64_t edelta = s1_arr_at(edge_waves, t);
                int64_t next_edges = s1_zset_add(acc_edges, edelta);
                s1_rc_drop(acc_edges);
                acc_edges = next_edges;
            }
            elen = 0;
            cur_ekrc = 0; cur_evrc = 0;
            if (acc_edges != 0 && s1_is_live_rt_obj(acc_edges) &&
                s1_hdr_kind(s1_chdr((const void *)(uintptr_t)acc_edges)) == S1_KIND_MAP_NODE) {
                int64_t ekk = s1_zset_kkind(acc_edges, 0);
                s1_zset_kv_rc_flags(acc_edges, ekk, &cur_ekrc, &cur_evrc);
                s1_nf_collect_pairs(
                    (const S1MapNode *)(uintptr_t)acc_edges, ekk, &eu, &ev, &elen, &ecap
                );
            }
        }
        int64_t *su = NULL, *sv = NULL, slen = 0, scap = 0;
        int cur_skrc = 0, cur_svrc = 0;
        if (acc_seeds != 0 && s1_is_live_rt_obj(acc_seeds) &&
            s1_hdr_kind(s1_chdr((const void *)(uintptr_t)acc_seeds)) == S1_KIND_MAP_NODE) {
            int64_t skk = s1_zset_kkind(acc_seeds, 0);
            s1_zset_kv_rc_flags(acc_seeds, skk, &cur_skrc, &cur_svrc);
            s1_nf_collect_pairs(
                (const S1MapNode *)(uintptr_t)acc_seeds, skk, &su, &sv, &slen, &scap
            );
        }
        int node_rc = (cur_skrc || cur_ekrc || cur_evrc) ? 1 : 0;
        int64_t node_kkind = 0;
        if (node_rc) {
            int64_t sample = 0;
            if (slen > 0 && su[0] != 0) sample = su[0];
            else if (elen > 0 && eu[0] != 0) sample = eu[0];
            else if (elen > 0 && ev[0] != 0) sample = ev[0];
            if (sample != 0 && s1_is_live_rt_obj(sample)) {
                const S1RcHdr *sh = s1_chdr((const void *)(uintptr_t)sample);
                node_kkind = (s1_hdr_kind(sh) == S1_KIND_STR && s1_hdr_aux(sh) == 0u) ? 1 : -1;
            } else {
                node_kkind = -1;
            }
        }
        int64_t reach = 0;
        for (int64_t i = 0; i < slen; ++i) {
            if (!s1_map_contains(reach, su[i], node_kkind)) {
                s1_dup_elem(su[i], (uint32_t)node_rc);
                reach = s1_map_set_rc(reach, su[i], 1, node_kkind, node_rc);
            }
        }
        free(su); free(sv);
        int converged = 0;
        for (int64_t step = 0; step < fuel; ++step) {
            int changed = 0;
            for (int64_t i = 0; i < elen; ++i) {
                if (s1_map_contains(reach, eu[i], node_kkind)
                    && !s1_map_contains(reach, ev[i], node_kkind)) {
                    s1_dup_elem(ev[i], (uint32_t)node_rc);
                    reach = s1_map_set_rc(reach, ev[i], 1, node_kkind, node_rc);
                    changed = 1;
                }
            }
            if (!changed) { converged = 1; break; }
        }
        if (!converged) {
            s1_rc_drop(reach);
            s1_rc_drop(acc_seeds);
            s1_rc_drop(acc_edges);
            s1_rc_drop(out);
            free(eu); free(ev);
            S1Word w = {bnd_tag, 0};
            return w;
        }
        out = s1_arr_push_rc(out, reach, 1);
    }
    s1_rc_drop(acc_seeds);
    s1_rc_drop(acc_edges);
    free(eu); free(ev);
    if (out != 0 && s1_chdr((const void *)(uintptr_t)out)->rc != S1_RC_IMMORTAL) {
        s1_nf_stream_track(out);
    }
    S1Word w = {0, out};
    return w;
}

S1Word s1_any_index(int64_t coll_ptr, int64_t idx) {
    S1Word miss = {1, 0};
    if (!s1_is_live_rt_obj(coll_ptr)) return miss;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)coll_ptr);
    uint32_t k = s1_hdr_kind(h);
    if (k == S1_KIND_ARR) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)coll_ptr;
        if (idx < 0 || idx >= a->len) return miss;
        int64_t v = s1_arr_at(a, idx);
        uint32_t erc = s1_arr_elem_rc(a);
        s1_dup_elem(v, erc);
        S1Word w = {erc ? 0 : 1, v};
        return w;
    }
    if (k == S1_KIND_MAP_NODE) {
        const S1MapNode *mn = (const S1MapNode *)(uintptr_t)coll_ptr;
        uint32_t fl = s1_m_flags(mn);
        uint32_t vrc = (fl >> 1) & 1u;
        S1Word w = s1_map_get(coll_ptr, idx, s1_m_kkind(mn), 1);
        if (w.tag != 0) return miss;
        S1Word out = {vrc ? 0 : 1, w.val};
        return out;
    }
    if (k == S1_KIND_STR) {
        const S1Str *s = (const S1Str *)(uintptr_t)coll_ptr;
        if (idx < 0 || idx >= s->len) return miss;
        S1Word w = {1, (int64_t)s->bytes[idx]};
        return w;
    }
    if (k == S1_KIND_PAIR || k == S1_KIND_BOX || k == S1_KIND_BOX_BIG) {
        return s1_box_get_rc_word(coll_ptr, idx);
    }
    return miss;
}

int64_t s1_val_abs(int64_t x) {
    if (s1_is_bi(x)) {
        if (s1_int_cmp_slow(x, 0, 12)) return s1_int_neg_slow(x);
        s1_int_dup(x);
        return x;
    }
    if (x == INT64_MIN) return s1_int_neg_slow(x);
    return s1_bi_sanitize_i64(x < 0 ? -x : x);
}

int64_t s1_val_units(int64_t x) {
    if (s1_is_live_heap_obj(x)) {
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)x);
        uint32_t k = s1_hdr_kind(h);
        if ((k == S1_KIND_PAIR || (k == S1_KIND_BOX && s1_hdr_aux(h) >= 2u))) {
            const int64_t *p = (const int64_t *)(uintptr_t)x;
            int w1_rc = (k == S1_KIND_PAIR) ? s1_pair_w1_is_rc(h, p) : s1_box_slot_is_rc(h, p, 1u);
            int64_t u = p[1];
            if (w1_rc && u != 0 && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)u)) == S1_KIND_STR) {
                s1_rc_dup(u);
                return u;
            }
        }
    }
    return s1_str_empty();
}

S1Word s1_any_field(int64_t x, int64_t slot) {
    return s1_box_get_rc_word(x, slot);
}

S1Word s1_unbox_any_tagged(int64_t w) {
    if (s1_is_live_heap_obj(w)) {
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)w);
        uint32_t k = s1_hdr_kind(h);
        uint32_t aux = s1_hdr_aux(h);
        if (k == S1_KIND_PAIR && aux != S1_PAIR_W0_RC && aux != S1_PAIR_BOTH_RC
            && !(aux == S1_PAIR_NONE && s1_hdr_hi48(h) == S1_PAIR_HI_RANGE)) {
            const int64_t *pw = (const int64_t *)(uintptr_t)w;
            int w1_rc = s1_pair_w1_is_rc(h, pw);
            s1_dup_elem(pw[1], (uint32_t)w1_rc);
            S1Word out = {pw[0], pw[1]};
            return out;
        }
        s1_rc_dup(w);
        S1Word out = {0, w};
        return out;
    }
    s1_int_dup(w);
    S1Word out = {0, w};
    return out;
}

static int64_t s1_str_from_cstr(const char *cs) {
    int64_t n = (int64_t)strlen(cs);
    if (n == 0) return s1_str_empty();
    S1Str *s = s1_str_alloc(n);
    memcpy(s->bytes, cs, (size_t)n);
    s1_str_finalize_ascii(s);
    return (int64_t)(uintptr_t)s;
}

int64_t s1_rat_to_str(int64_t r_ptr);

static int64_t s1_serialize_text_known(int64_t val, int is_rc);

static int64_t s1_serialize_map_rec(const S1MapNode *n, int krc, int vrc, int64_t parts) {
    if (n == NULL) return parts;
    parts = s1_serialize_map_rec(n->left, krc, vrc, parts);
    int64_t ks = s1_serialize_text_known(n->key, krc);
    int64_t col = s1_str_from_cstr(":");
    int64_t vs = s1_serialize_text_known(n->val, vrc);
    int64_t t1 = s1_str_concat(ks, col);
    int64_t ent = s1_str_concat(t1, vs);
    s1_rc_drop(ks); s1_rc_drop(col); s1_rc_drop(vs); s1_rc_drop(t1);
    parts = s1_arr_push_rc(parts, ent, 1);
    return s1_serialize_map_rec(n->right, krc, vrc, parts);
}

static int64_t s1_serialize_text_known(int64_t val, int is_rc) {
    if (!is_rc) return s1_int_to_dec(val);
    if (val == 0) return s1_str_from_cstr("0");
    if (s1_is_bi(val)) return s1_int_to_dec(val);
    if (!s1_is_heap_ptr(val)) return s1_int_to_dec(val);
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)val);
    uint32_t k = s1_hdr_kind(h);
    uint32_t aux = s1_hdr_aux(h);
    if (k == S1_KIND_STR) {
        if (aux == S1_AUX_RAT) return s1_rat_to_str(val);
        if (aux == S1_AUX_BIGINT) return (int64_t)(uintptr_t)s1_bi_to_s1str((const S1BigInt *)(uintptr_t)val);
        s1_rc_dup(val);
        return val;
    }
    if (k == S1_KIND_ARR) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)val;
        int elem_rc = (int)s1_arr_elem_rc(a);
        int64_t parts = s1_arr_empty();
        for (int64_t i = 0; i < a->len; ++i) {
            parts = s1_arr_push_rc(parts, s1_serialize_text_known(s1_arr_at(a, i), elem_rc), 1);
        }
        int64_t sep = s1_str_from_cstr(",");
        int64_t body = s1_str_join(parts, sep);
        s1_rc_drop(parts); s1_rc_drop(sep);
        int64_t lb = s1_str_from_cstr("["), rb = s1_str_from_cstr("]");
        int64_t t1 = s1_str_concat(lb, body);
        int64_t out = s1_str_concat(t1, rb);
        s1_rc_drop(lb); s1_rc_drop(rb); s1_rc_drop(body); s1_rc_drop(t1);
        return out;
    }
    if (k == S1_KIND_BOX || k == S1_KIND_BOX_BIG || k == S1_KIND_PAIR) {
        size_t nw = (k == S1_KIND_PAIR) ? 2u : (k == S1_KIND_BOX_BIG ? (size_t)s1_hdr_hi48(h) : (size_t)aux);
        const int64_t *p = (const int64_t *)(uintptr_t)val;
        int64_t parts = s1_arr_empty();
        for (size_t i = 0u; i < nw; ++i) {
            int slot_rc = (k == S1_KIND_PAIR)
                ? (i == 0u ? (aux == S1_PAIR_W0_RC || aux == S1_PAIR_BOTH_RC) : s1_pair_w1_is_rc(h, p))
                : s1_box_slot_is_rc(h, p, (uint32_t)i);
            parts = s1_arr_push_rc(parts, s1_serialize_text_known(p[i], slot_rc), 1);
        }
        int64_t sep = s1_str_from_cstr(",");
        int64_t body = s1_str_join(parts, sep);
        s1_rc_drop(parts); s1_rc_drop(sep);
        int64_t lb = s1_str_from_cstr("{"), rb = s1_str_from_cstr("}");
        int64_t t1 = s1_str_concat(lb, body);
        int64_t out = s1_str_concat(t1, rb);
        s1_rc_drop(lb); s1_rc_drop(rb); s1_rc_drop(body); s1_rc_drop(t1);
        return out;
    }
    if (k == S1_KIND_MAP_NODE) {
        const S1MapNode *m = (const S1MapNode *)(uintptr_t)val;
        int krc = (aux & 1u) != 0u ? 1 : 0;
        int vrc = (aux & 2u) != 0u ? 1 : 0;
        int64_t parts = s1_serialize_map_rec(m, krc, vrc, s1_arr_empty());
        int64_t sep = s1_str_from_cstr(",");
        int64_t body = s1_str_join(parts, sep);
        s1_rc_drop(parts); s1_rc_drop(sep);
        int64_t lb = s1_str_from_cstr("{"), rb = s1_str_from_cstr("}");
        int64_t t1 = s1_str_concat(lb, body);
        int64_t out = s1_str_concat(t1, rb);
        s1_rc_drop(lb); s1_rc_drop(rb); s1_rc_drop(body); s1_rc_drop(t1);
        return out;
    }
    return s1_str_from_cstr("{}");
}

int64_t s1_serialize_text(int64_t val) {
    if (val == 0 || s1_is_bi(val) || !s1_is_heap_ptr(val)) return s1_int_to_dec(val);
    return s1_serialize_text_known(val, 1);
}

int64_t s1_serialize_bytes(int64_t val) {
    if (s1_is_live_rt_obj(val)) {
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)val);
        if (s1_hdr_kind(h) == S1_KIND_STR && s1_hdr_aux(h) == 0u) {
            s1_rc_dup(val);
            return val;
        }
    }
    s1_rt_fatal("s1_serialize_bytes", "binary grammar serializeBytes on structs/non-bytes is not supported in compiled programs");
    return s1_str_empty();
}

typedef int64_t (*S1Clo0)(int64_t env);
typedef int64_t (*S1Clo3)(int64_t env, int64_t a0, int64_t a1, int64_t a2);

int64_t s1_dyn_call0(int64_t clo_ptr) {
    if (!s1_is_heap_ptr(clo_ptr)) return 0;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    if (clo[0] == 0) return 0;
    if (s1_clo_env_is_rc(clo_ptr)) s1_rc_dup(clo[1]);
    return ((S1Clo0)(uintptr_t)clo[0])(clo[1]);
}

int64_t s1_dyn_call1(int64_t clo_ptr, int64_t a0) {
    if (!s1_is_heap_ptr(clo_ptr)) return 0;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    if (clo[0] == 0) return 0;
    if (s1_clo_env_is_rc(clo_ptr)) s1_rc_dup(clo[1]);
    return ((S1Clo1)(uintptr_t)clo[0])(clo[1], a0);
}

int64_t s1_dyn_call2(int64_t clo_ptr, int64_t a0, int64_t a1) {
    if (!s1_is_heap_ptr(clo_ptr)) return 0;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    if (clo[0] == 0) return 0;
    if (s1_clo_env_is_rc(clo_ptr)) s1_rc_dup(clo[1]);
    return ((S1Clo2)(uintptr_t)clo[0])(clo[1], a0, a1);
}

int64_t s1_dyn_call3(int64_t clo_ptr, int64_t a0, int64_t a1, int64_t a2) {
    if (!s1_is_heap_ptr(clo_ptr)) return 0;
    const int64_t *clo = (const int64_t *)(uintptr_t)clo_ptr;
    if (clo[0] == 0) return 0;
    if (s1_clo_env_is_rc(clo_ptr)) s1_rc_dup(clo[1]);
    return ((S1Clo3)(uintptr_t)clo[0])(clo[1], a0, a1, a2);
}

int64_t s1_any_slice(int64_t ptr, int64_t lo, int64_t hi) {
    if (!s1_is_heap_ptr(ptr)) return s1_arr_empty();
    uint32_t k = s1_hdr_kind(s1_chdr((const void *)(uintptr_t)ptr));
    if (k == S1_KIND_STR) return s1_str_slice(ptr, lo, hi);
    if (k == S1_KIND_ARR) return s1_arr_slice(ptr, lo, hi);
    return s1_arr_empty();
}

int64_t s1_any_push(int64_t ptr, int64_t val) {
    if (ptr == 0) {
        uint32_t erc = s1_is_live_rt_obj(val) ? 1u : 0u;
        s1_dup_elem(val, erc);
        return s1_arr_push_rc(s1_arr_empty(), val, (int64_t)erc);
    }
    const S1Arr *a = (const S1Arr *)(uintptr_t)ptr;
    uint32_t erc = s1_arr_elem_rc(a);
    if (!erc && a->len == 0 && s1_is_live_rt_obj(val)) erc = 1u;
    s1_rc_dup(ptr);
    s1_dup_elem(val, erc);
    return s1_arr_push_rc(ptr, val, (int64_t)erc);
}

int64_t s1_any_pop(int64_t ptr) {
    const S1Arr *a = ptr != 0 ? (const S1Arr *)(uintptr_t)ptr : g_empty_arr_ptr;
    return a->len > 0 ? s1_arr_slice(ptr, 0, a->len - 1) : s1_arr_empty();
}

int64_t s1_any_set(int64_t ptr, int64_t k, int64_t v) {
    if (ptr == 0) {
        uint32_t krc = s1_is_live_rt_obj(k) ? 1u : 0u;
        uint32_t vrc = s1_is_live_rt_obj(v) ? 1u : 0u;
        int64_t kk = 0;
        if (krc) {
            const S1RcHdr *kh = s1_chdr((const void *)(uintptr_t)k);
            kk = (s1_hdr_kind(kh) == S1_KIND_STR && s1_hdr_aux(kh) == 0u) ? 1 : -1;
        }
        s1_dup_elem(k, krc);
        s1_dup_elem(v, vrc);
        return s1_map_set_rc(0, k, v, kk, (int64_t)(krc | (vrc << 1)));
    }
    uint32_t kind = s1_hdr_kind(s1_chdr((const void *)(uintptr_t)ptr));
    if (kind == S1_KIND_MAP_NODE) {
        const S1MapNode *mn = (const S1MapNode *)(uintptr_t)ptr;
        uint32_t fl = s1_m_flags(mn);
        int64_t kk = s1_m_kkind(mn);
        s1_rc_dup(ptr);
        s1_dup_elem(k, fl & 1u);
        s1_dup_elem(v, (fl >> 1) & 1u);
        return s1_map_set_rc(ptr, k, v, kk, (int64_t)fl);
    }
    if (kind == S1_KIND_ARR) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)ptr;
        uint32_t erc = s1_arr_elem_rc(a);
        s1_rc_dup(ptr);
        s1_dup_elem(v, erc);
        S1Word w = s1_arr_set_checked_rc(ptr, k, v, 1, (int64_t)erc);
        return w.tag == 0 ? w.val : s1_arr_empty();
    }
    return ptr;
}

static int64_t s1_set_union_rec(const S1MapNode *n, int64_t acc, int64_t kkind, int64_t kv_rc) {
    if (!n) return acc;
    acc = s1_set_union_rec(n->left, acc, kkind, kv_rc);
    s1_dup_elem(n->key, (uint32_t)(kv_rc & 1));
    s1_dup_elem(n->val, (uint32_t)((kv_rc >> 1) & 1));
    acc = s1_map_set_rc(acc, n->key, n->val, kkind, kv_rc);
    return s1_set_union_rec(n->right, acc, kkind, kv_rc);
}

int64_t s1_set_union(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == 0) { if (b_ptr) s1_rc_dup(b_ptr); return b_ptr; }
    if (b_ptr == 0) { s1_rc_dup(a_ptr); return a_ptr; }
    if (s1_rt_strict_on()) {
        s1_strict_audit_ptr(a_ptr, "s1_set_union(a)");
        s1_strict_audit_ptr(b_ptr, "s1_set_union(b)");
    }
    const S1RcHdr *ha = s1_chdr((const void *)(uintptr_t)a_ptr);
    if (s1_is_iset(ha)) {
        return s1_iset_union_impl((const S1ISet *)(uintptr_t)a_ptr, (const S1ISet *)(uintptr_t)b_ptr);
    }
    uint32_t ka = s1_hdr_kind(ha);
    if (ka == S1_KIND_ARR) {
        int64_t cat = s1_arr_concat(a_ptr, b_ptr);
        int64_t res = s1_arr_dedup(cat);
        s1_rc_drop(cat);
        return res;
    }
    const S1MapNode *ma = (const S1MapNode *)(uintptr_t)a_ptr;
    uint32_t fl = s1_m_flags(ma) | S1_MAP_FLAG_SET;
    int64_t kk = s1_m_kkind(ma);
    s1_rc_dup(a_ptr);
    return s1_set_union_rec((const S1MapNode *)(uintptr_t)b_ptr, a_ptr, kk, (int64_t)fl);
}

static int64_t s1_set_diff_rec(const S1MapNode *n, int64_t acc, int64_t kkind) {
    if (!n) return acc;
    acc = s1_set_diff_rec(n->left, acc, kkind);
    acc = s1_map_remove(acc, n->key, kkind);
    return s1_set_diff_rec(n->right, acc, kkind);
}

int64_t s1_set_diff(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == 0) return 0;
    if (b_ptr == 0) { s1_rc_dup(a_ptr); return a_ptr; }
    if (s1_rt_strict_on()) {
        s1_strict_audit_ptr(a_ptr, "s1_set_diff(a)");
        s1_strict_audit_ptr(b_ptr, "s1_set_diff(b)");
    }
    const S1RcHdr *ha = s1_chdr((const void *)(uintptr_t)a_ptr);
    if (s1_is_iset(ha)) {
        return s1_iset_diff_impl((const S1ISet *)(uintptr_t)a_ptr, (const S1ISet *)(uintptr_t)b_ptr);
    }
    uint32_t ka = s1_hdr_kind(ha);
    if (ka == S1_KIND_ARR) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
        uint32_t erc = s1_arr_elem_rc(a);
        int64_t out = s1_arr_empty();
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t v = s1_arr_at(a, i);
            if (!s1_coll_contains(b_ptr, v)) {
                s1_dup_elem(v, erc);
                out = s1_arr_push_rc(out, v, (int64_t)erc);
            }
        }
        return out;
    }
    const S1MapNode *ma = (const S1MapNode *)(uintptr_t)a_ptr;
    int64_t kk = s1_m_kkind(ma);
    s1_rc_dup(a_ptr);
    return s1_set_diff_rec((const S1MapNode *)(uintptr_t)b_ptr, a_ptr, kk);
}

static int64_t s1_set_inter_rec(const S1MapNode *n, int64_t b_ptr, int64_t acc, int64_t kkind, int64_t kv_rc) {
    if (!n) return acc;
    acc = s1_set_inter_rec(n->left, b_ptr, acc, kkind, kv_rc);
    if (s1_map_contains(b_ptr, n->key, kkind)) {
        s1_dup_elem(n->key, (uint32_t)(kv_rc & 1));
        s1_dup_elem(n->val, (uint32_t)((kv_rc >> 1) & 1));
        acc = s1_map_set_rc(acc, n->key, n->val, kkind, kv_rc);
    }
    return s1_set_inter_rec(n->right, b_ptr, acc, kkind, kv_rc);
}

int64_t s1_set_intersect(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == 0 || b_ptr == 0) return 0;
    if (s1_rt_strict_on()) {
        s1_strict_audit_ptr(a_ptr, "s1_set_intersect(a)");
        s1_strict_audit_ptr(b_ptr, "s1_set_intersect(b)");
    }
    const S1RcHdr *ha = s1_chdr((const void *)(uintptr_t)a_ptr);
    if (s1_is_iset(ha)) {
        return s1_iset_intersect_impl((const S1ISet *)(uintptr_t)a_ptr, (const S1ISet *)(uintptr_t)b_ptr);
    }
    uint32_t ka = s1_hdr_kind(ha);
    if (ka == S1_KIND_ARR) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
        uint32_t erc = s1_arr_elem_rc(a);
        int64_t out = s1_arr_empty();
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t v = s1_arr_at(a, i);
            if (s1_coll_contains(b_ptr, v) && !s1_coll_contains(out, v)) {
                s1_dup_elem(v, erc);
                out = s1_arr_push_rc(out, v, (int64_t)erc);
            }
        }
        return out;
    }
    const S1MapNode *ma = (const S1MapNode *)(uintptr_t)a_ptr;
    uint32_t fl = s1_m_flags(ma) | S1_MAP_FLAG_SET;
    int64_t kk = s1_m_kkind(ma);
    return s1_set_inter_rec(ma, b_ptr, 0, kk, (int64_t)fl);
}

/* ZSet (key -> arbitrary-precision int weight stored in S1MapNode; (k, v) pairs use S1_KIND_BOX(2), kkind=2) */
static int64_t s1_zset_insert_with_kind(int64_t z_ptr, int64_t k, int64_t w, int64_t kkind) {
    if (z_ptr != 0) {
        if (kkind != 0) {
            if (!s1_is_live_rt_obj(k)) {
                s1_rt_fatal("s1_zset_insert", "key type mismatch: non-object key inserted into RC/pair Z-set");
            }
            const S1RcHdr *kh = s1_chdr((const void *)(uintptr_t)k);
            if (kkind == 1 && !(s1_hdr_kind(kh) == S1_KIND_STR && s1_hdr_aux(kh) == 0u)) {
                s1_rt_fatal("s1_zset_insert", "key type mismatch: non-string key inserted into string Z-set");
            }
            if (kkind == 2 && !(s1_hdr_kind(kh) == S1_KIND_BOX && s1_hdr_aux(kh) == 2u)) {
                s1_rt_fatal("s1_zset_insert", "key type mismatch: non-pair key inserted into (k, v) pair Z-set");
            }
        } else if (s1_is_live_rt_obj(k)) {
            s1_rt_fatal("s1_zset_insert", "key type mismatch: RC object inserted into scalar Z-set");
        }
    }
    int64_t krc = (kkind != 0) ? 1 : 0;
    S1Word prev = s1_map_get(z_ptr, k, kkind, 1);
    int64_t old_w = (prev.tag == 0) ? prev.val : 0;
    int64_t nw = s1_int_add_slow(old_w, w);
    if (prev.tag == 0) s1_int_drop(old_w);
    if (z_ptr) s1_rc_dup(z_ptr);
    if (nw == 0) return s1_map_remove(z_ptr, k, kkind);
    s1_dup_elem(k, (uint32_t)krc);
    return s1_map_set_rc(z_ptr, k, nw, kkind, krc);
}

static int64_t s1_zset_insert_rc(int64_t z_ptr, int64_t k, int64_t w, int k_is_rc) {
    int64_t kkind;
    if (z_ptr != 0) {
        kkind = s1_zset_kkind(z_ptr, 0);
    } else if (!k_is_rc || k == 0) {
        kkind = 0;
    } else {
        const S1RcHdr *kh = s1_chdr((const void *)(uintptr_t)k);
        if (s1_hdr_kind(kh) == S1_KIND_BOX && s1_hdr_aux(kh) == 2u) kkind = 2;
        else if (s1_hdr_kind(kh) == S1_KIND_STR && s1_hdr_aux(kh) == 0u) kkind = 1;
        else kkind = -1;
    }
    return s1_zset_insert_with_kind(z_ptr, k, w, kkind);
}

int64_t s1_zset_insert_krc(int64_t z_ptr, int64_t k, int64_t w, int64_t k_is_rc) {
    return s1_zset_insert_rc(z_ptr, k, w, k_is_rc != 0 ? 1 : 0);
}

int64_t s1_zset_insert(int64_t z_ptr, int64_t k, int64_t w) {
    int64_t kkind = s1_zset_kkind(z_ptr, k);
    return s1_zset_insert_with_kind(z_ptr, k, w, kkind);
}

static int64_t s1_zset_neg_rec(const S1MapNode *n, int64_t acc, int64_t kkind, int64_t krc) {
    if (!n) return acc;
    acc = s1_zset_neg_rec(n->left, acc, kkind, krc);
    s1_dup_elem(n->key, (uint32_t)krc);
    int64_t nw = s1_int_neg_slow(n->val);
    acc = s1_map_set_rc(acc, n->key, nw, kkind, krc);
    return s1_zset_neg_rec(n->right, acc, kkind, krc);
}

int64_t s1_zset_negate(int64_t z_ptr) {
    if (z_ptr == 0) return 0;
    int64_t kkind = s1_zset_kkind(z_ptr, 0);
    int64_t krc = (kkind != 0) ? 1 : 0;
    return s1_zset_neg_rec((const S1MapNode *)(uintptr_t)z_ptr, 0, kkind, krc);
}

static int64_t s1_zset_add_rec(const S1MapNode *n, int64_t acc, int k_is_rc) {
    if (!n) return acc;
    acc = s1_zset_add_rec(n->left, acc, k_is_rc);
    int64_t next = s1_zset_insert_rc(acc, n->key, n->val, k_is_rc);
    s1_rc_drop(acc);
    return s1_zset_add_rec(n->right, next, k_is_rc);
}

int64_t s1_zset_add(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == 0) { if (b_ptr) s1_rc_dup(b_ptr); return b_ptr; }
    if (b_ptr == 0) { s1_rc_dup(a_ptr); return a_ptr; }
    s1_rc_dup(a_ptr);
    const S1MapNode *bn = (const S1MapNode *)(uintptr_t)b_ptr;
    int k_is_rc = (s1_m_flags(bn) & 1u) != 0u ? 1 : 0;
    return s1_zset_add_rec(bn, a_ptr, k_is_rc);
}

static int64_t s1_zset_dist_rec(const S1MapNode *n, int64_t acc, int64_t kkind, int64_t krc) {
    if (!n) return acc;
    acc = s1_zset_dist_rec(n->left, acc, kkind, krc);
    if (s1_zset_weight_is_pos(n->val)) {
        s1_dup_elem(n->key, (uint32_t)krc);
        acc = s1_map_set_rc(acc, n->key, 1, kkind, krc);
    }
    return s1_zset_dist_rec(n->right, acc, kkind, krc);
}

int64_t s1_zset_distinct(int64_t z_ptr) {
    if (z_ptr == 0) return 0;
    int64_t kkind = s1_zset_kkind(z_ptr, 0);
    int64_t krc = (kkind != 0) ? 1 : 0;
    return s1_zset_dist_rec((const S1MapNode *)(uintptr_t)z_ptr, 0, kkind, krc);
}

int64_t s1_zset_insert_triple(int64_t z_ptr, int64_t tup_ptr) {
    if (s1_is_heap_ptr(tup_ptr)) {
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)tup_ptr);
        if (s1_hdr_kind(h) == S1_KIND_BOX && s1_hdr_aux(h) >= 3u) {
            const int64_t *ws = (const int64_t *)(uintptr_t)tup_ptr;
            int k_rc = s1_box_slot_is_rc(h, ws, 0u);
            int v_rc = s1_box_slot_is_rc(h, ws, 1u);
            return s1_zset_insert_kv_pair_rc(z_ptr, ws[0], ws[1], ws[2], k_rc, v_rc);
        }
    }
    if (z_ptr) s1_rc_dup(z_ptr);
    return z_ptr;
}

static int64_t s1_zset_sum_rec(const S1MapNode *n, int64_t acc) {
    if (!n) return acc;
    acc = s1_zset_sum_rec(n->left, acc);
    int64_t nxt = s1_int_add_slow(acc, n->val);
    s1_int_drop(acc);
    return s1_zset_sum_rec(n->right, nxt);
}

int64_t s1_zset_count(int64_t z_ptr) {
    if (z_ptr == 0 || !s1_is_heap_ptr(z_ptr)) return 0;
    if (s1_hdr_kind(s1_chdr((const void *)(uintptr_t)z_ptr)) != S1_KIND_MAP_NODE) return 0;
    return s1_zset_sum_rec((const S1MapNode *)(uintptr_t)z_ptr, 0);
}

static int64_t s1_int_emod_pos(int64_t a, int64_t m) {
    int64_t r = s1_int_mod_slow(a, m);
    if (s1_scalar_cmp(r, 0) < 0) {
        int64_t r2 = s1_int_add_slow(r, m);
        s1_int_drop(r);
        r = r2;
    }
    return r;
}

static int64_t s1_zset_filter_rec(
    const S1MapNode *n,
    int64_t acc,
    int64_t kkind,
    int64_t krc,
    int kv_krc,
    int kv_vrc,
    int64_t pred_tag,
    int64_t param
) {
    if (!n) return acc;
    acc = s1_zset_filter_rec(n->left, acc, kkind, krc, kv_krc, kv_vrc, pred_tag, param);
    int64_t k = 0, v = 0;
    s1_zset_unpack_kv(n->key, kkind, &k, &v);
    int keep = 0;
    switch (pred_tag) {
        case 0: keep = 1; break;
        case 1: keep = (!kv_vrc && s1_scalar_cmp(v, param) > 0); break;
        case 2: keep = (!kv_vrc && s1_scalar_cmp(v, param) < 0); break;
        case 3: keep = (!kv_krc && s1_scalar_cmp(k, param) >= 0); break;
        case 4: keep = (!kv_krc && s1_scalar_cmp(k, param) < 0); break;
        case 5:
            if (!kv_vrc && s1_scalar_cmp(param, 0) > 0) {
                int64_t rem = s1_int_mod_slow(v, param);
                keep = (s1_scalar_cmp(rem, 0) == 0);
                s1_int_drop(rem);
            }
            break;
        case 6: keep = s1_zset_weight_is_pos(n->val); break;
        default: keep = 0; break;
    }
    if (keep) {
        s1_dup_elem(n->key, (uint32_t)krc);
        s1_int_dup(n->val);
        acc = s1_map_set_rc(acc, n->key, n->val, kkind, krc);
    }
    return s1_zset_filter_rec(n->right, acc, kkind, krc, kv_krc, kv_vrc, pred_tag, param);
}

int64_t s1_zset_filter(int64_t z_ptr, int64_t pred_tag, int64_t param) {
    if (z_ptr == 0 || !s1_is_heap_ptr(z_ptr)) return 0;
    if (s1_hdr_kind(s1_chdr((const void *)(uintptr_t)z_ptr)) != S1_KIND_MAP_NODE) return 0;
    int64_t kkind = s1_zset_kkind(z_ptr, 0);
    int64_t krc = (kkind != 0) ? 1 : 0;
    int kv_krc = 0, kv_vrc = 0;
    s1_zset_kv_rc_flags(z_ptr, kkind, &kv_krc, &kv_vrc);
    return s1_zset_filter_rec((const S1MapNode *)(uintptr_t)z_ptr, 0, kkind, krc, kv_krc, kv_vrc, pred_tag, param);
}

static int64_t s1_zset_map_rec(
    const S1MapNode *n,
    int64_t acc,
    int64_t kkind,
    int kv_krc,
    int kv_vrc,
    int64_t map_tag,
    int64_t param
) {
    if (!n) return acc;
    acc = s1_zset_map_rec(n->left, acc, kkind, kv_krc, kv_vrc, map_tag, param);
    int64_t k = 0, v = 0;
    s1_zset_unpack_kv(n->key, kkind, &k, &v);
    int k_owned = 0, v_owned = 0;
    switch (map_tag) {
        case 0: break;
        case 1: if (!kv_vrc) { v = s1_int_add_slow(v, param); v_owned = 1; } break;
        case 2: if (!kv_vrc) { v = s1_int_mul_slow(v, param); v_owned = 1; } break;
        case 3: if (!kv_krc) { k = s1_int_add_slow(k, param); k_owned = 1; } break;
        case 4: if (!kv_krc) { k = s1_int_mul_slow(k, param); k_owned = 1; } break;
        case 5: if (!kv_krc && s1_scalar_cmp(param, 0) > 0) { k = s1_int_emod_pos(k, param); k_owned = 1; } break;
        default: break;
    }
    int64_t next = (kkind == 2)
        ? s1_zset_insert_kv_pair_rc(acc, k, v, n->val, kv_krc, kv_vrc)
        : s1_zset_insert(acc, k, n->val);
    if (k_owned) s1_int_drop(k);
    if (v_owned) s1_int_drop(v);
    s1_rc_drop(acc);
    return s1_zset_map_rec(n->right, next, kkind, kv_krc, kv_vrc, map_tag, param);
}

int64_t s1_zset_map(int64_t z_ptr, int64_t map_tag, int64_t param) {
    if (z_ptr == 0 || !s1_is_heap_ptr(z_ptr)) return 0;
    if (s1_hdr_kind(s1_chdr((const void *)(uintptr_t)z_ptr)) != S1_KIND_MAP_NODE) return 0;
    int64_t kkind = s1_zset_kkind(z_ptr, 0);
    int kv_krc = 0, kv_vrc = 0;
    s1_zset_kv_rc_flags(z_ptr, kkind, &kv_krc, &kv_vrc);
    return s1_zset_map_rec((const S1MapNode *)(uintptr_t)z_ptr, 0, kkind, kv_krc, kv_vrc, map_tag, param);
}

static void s1_zset_collect_triples(
    const S1MapNode *n,
    int64_t kkind,
    int64_t **ks,
    int64_t **vs,
    int64_t **ws,
    int64_t *len,
    int64_t *cap
) {
    if (!n) return;
    s1_zset_collect_triples(n->left, kkind, ks, vs, ws, len, cap);
    if (*len == *cap) {
        int64_t ncap = (*cap == 0) ? 16 : (*cap * 2);
        if (ncap <= *cap || (uint64_t)ncap > SIZE_MAX / sizeof(int64_t)) {
            s1_oom_abort("s1_zset_collect_triples");
        }
        int64_t *nk = (int64_t *)realloc(*ks, (size_t)ncap * sizeof(int64_t));
        int64_t *nv = (int64_t *)realloc(*vs, (size_t)ncap * sizeof(int64_t));
        int64_t *nw = (int64_t *)realloc(*ws, (size_t)ncap * sizeof(int64_t));
        if (nk == NULL || nv == NULL || nw == NULL) s1_oom_abort("s1_zset_collect_triples");
        *ks = nk;
        *vs = nv;
        *ws = nw;
        *cap = ncap;
    }
    int64_t k = 0, v = 0;
    s1_zset_unpack_kv(n->key, kkind, &k, &v);
    (*ks)[*len] = k;
    (*vs)[*len] = v;
    (*ws)[*len] = n->val;
    (*len)++;
    s1_zset_collect_triples(n->right, kkind, ks, vs, ws, len, cap);
}

typedef struct S1JoinRow {
    int64_t k;
    int64_t va;
    int64_t vb;
    int64_t w;
    uint8_t rc_flags; /* bit 0: k_rc, bit 1: va_rc, bit 2: vb_rc */
} S1JoinRow;

/* O(n + m) two-pointer merge join over sorted AVL-collected triples (handles RC/text keys + BigInt weights). */
static void s1_zset_join_accum(
    int64_t a_ptr,
    int64_t b_ptr,
    S1JoinRow **rows,
    int64_t *rlen,
    int64_t *rcap
) {
    if (a_ptr == 0 || b_ptr == 0 || !s1_is_heap_ptr(a_ptr) || !s1_is_heap_ptr(b_ptr)) return;
    if (s1_hdr_kind(s1_chdr((const void *)(uintptr_t)a_ptr)) != S1_KIND_MAP_NODE) return;
    if (s1_hdr_kind(s1_chdr((const void *)(uintptr_t)b_ptr)) != S1_KIND_MAP_NODE) return;
    int64_t *ak = NULL, *av = NULL, *aw = NULL, alen = 0, acap = 0;
    int64_t *bk = NULL, *bv = NULL, *bw = NULL, blen = 0, bcap = 0;
    int64_t ka = s1_zset_kkind(a_ptr, 0);
    int64_t kb = s1_zset_kkind(b_ptr, 0);
    int ka_krc = 0, ka_vrc = 0, kb_krc = 0, kb_vrc = 0;
    s1_zset_kv_rc_flags(a_ptr, ka, &ka_krc, &ka_vrc);
    s1_zset_kv_rc_flags(b_ptr, kb, &kb_krc, &kb_vrc);
    if (ka_krc != kb_krc) return;
    s1_zset_collect_triples((const S1MapNode *)(uintptr_t)a_ptr, ka, &ak, &av, &aw, &alen, &acap);
    s1_zset_collect_triples((const S1MapNode *)(uintptr_t)b_ptr, kb, &bk, &bv, &bw, &blen, &bcap);
    int64_t i = 0, j = 0;
    int k_rc = ka_krc;
    int fast_i64 = (!k_rc && g_s1_bigint_active == 0);
    uint8_t row_rf = (uint8_t)((k_rc ? 1u : 0u) | (ka_vrc ? 2u : 0u) | (kb_vrc ? 4u : 0u));
    while (i < alen && j < blen) {
        int c;
        if (fast_i64) c = (ak[i] > bk[j]) - (ak[i] < bk[j]);
        else if (k_rc) c = s1_val_cmp_rc(ak[i], bk[j], 1, 1);
        else c = s1_scalar_cmp(ak[i], bk[j]);
        if (c < 0) {
            ++i;
        } else if (c > 0) {
            ++j;
        } else {
            int64_t ie = i + 1;
            while (ie < alen) {
                int eq = fast_i64
                    ? (ak[ie] == ak[i])
                    : (k_rc ? (s1_val_eq_rc(ak[ie], ak[i], 1, 1) != 0) : (s1_scalar_cmp(ak[ie], ak[i]) == 0));
                if (!eq) break;
                ++ie;
            }
            int64_t je = j + 1;
            while (je < blen) {
                int eq = fast_i64
                    ? (bk[je] == bk[j])
                    : (k_rc ? (s1_val_eq_rc(bk[je], bk[j], 1, 1) != 0) : (s1_scalar_cmp(bk[je], bk[j]) == 0));
                if (!eq) break;
                ++je;
            }
            for (int64_t ii = i; ii < ie; ++ii) {
                for (int64_t jj = j; jj < je; ++jj) {
                    int64_t w = s1_int_mul_slow(aw[ii], bw[jj]);
                    if (w != 0) {
                        if (*rlen == *rcap) {
                            int64_t ncap = (*rcap == 0) ? 16 : (*rcap * 2);
                            if (ncap <= *rcap || (uint64_t)ncap > SIZE_MAX / sizeof(S1JoinRow)) {
                                s1_oom_abort("s1_zset_join_accum");
                            }
                            S1JoinRow *nr = (S1JoinRow *)realloc(*rows, (size_t)ncap * sizeof(S1JoinRow));
                            if (nr == NULL) s1_oom_abort("s1_zset_join_accum");
                            *rows = nr;
                            *rcap = ncap;
                        }
                        (*rows)[*rlen].k = ak[ii];
                        (*rows)[*rlen].va = av[ii];
                        (*rows)[*rlen].vb = bv[jj];
                        (*rows)[*rlen].w = w;
                        (*rows)[*rlen].rc_flags = row_rf;
                        (*rlen)++;
                    }
                }
            }
            i = ie;
            j = je;
        }
    }
    free(ak); free(av); free(aw);
    free(bk); free(bv); free(bw);
}

static inline int s1_join_val_cmp(int64_t x, int64_t y, int is_rc) {
    if (x == y) return 0;
    if (is_rc) return s1_val_cmp_rc(x, y, 1, 1);
    if (__builtin_expect(g_s1_bigint_active == 0, 1)) return (x > y) - (x < y);
    return s1_scalar_cmp(x, y);
}

static inline int s1_join_val_eq(int64_t x, int64_t y, int is_rc) {
    if (x == y) return 1;
    return is_rc ? (s1_val_eq_rc(x, y, 1, 1) != 0) : (s1_scalar_eq(x, y) != 0);
}

static inline int s1_join_row_lt(const S1JoinRow *a, const S1JoinRow *b) {
    uint8_t rf = (uint8_t)(a->rc_flags | b->rc_flags);
    if (__builtin_expect(rf == 0u && g_s1_bigint_active == 0, 1)) {
        if (a->k != b->k) return a->k < b->k;
        if (a->va != b->va) return a->va < b->va;
        return a->vb < b->vb;
    }
    int c = s1_join_val_cmp(a->k, b->k, (rf & 1u) != 0u);
    if (c != 0) return c < 0;
    c = s1_join_val_cmp(a->va, b->va, (rf & 2u) != 0u);
    if (c != 0) return c < 0;
    return s1_join_val_cmp(a->vb, b->vb, (rf & 4u) != 0u) < 0;
}

static void s1_join_rows_sift_down(S1JoinRow *a, size_t root, size_t end) {
    while (root * 2u + 1u < end) {
        size_t child = root * 2u + 1u;
        if (child + 1u < end && s1_join_row_lt(&a[child], &a[child + 1u])) child += 1u;
        if (s1_join_row_lt(&a[root], &a[child])) {
            S1JoinRow tmp = a[root];
            a[root] = a[child];
            a[child] = tmp;
            root = child;
        } else {
            break;
        }
    }
}

static void s1_join_rows_sort(S1JoinRow *a, size_t n) {
    if (n <= 1u) return;
    for (size_t i = n / 2u; i > 0u; --i) s1_join_rows_sift_down(a, i - 1u, n);
    for (size_t end = n; end > 1u; --end) {
        S1JoinRow tmp = a[0];
        a[0] = a[end - 1u];
        a[end - 1u] = tmp;
        s1_join_rows_sift_down(a, 0u, end - 1u);
    }
}

static int64_t s1_join_rows_to_arr(S1JoinRow *rows, int64_t rlen) {
    if (rlen > 1) s1_join_rows_sort(rows, (size_t)rlen);
    int64_t out = s1_arr_empty();
    int64_t i = 0;
    while (i < rlen) {
        int64_t w = rows[i].w;
        uint8_t rf = rows[i].rc_flags;
        int64_t j = i + 1;
        while (j < rlen) {
            uint8_t crf = (uint8_t)(rf | rows[j].rc_flags);
            if (!s1_join_val_eq(rows[j].k, rows[i].k, (crf & 1u) != 0u)
                || !s1_join_val_eq(rows[j].va, rows[i].va, (crf & 2u) != 0u)
                || !s1_join_val_eq(rows[j].vb, rows[i].vb, (crf & 4u) != 0u)) {
                break;
            }
            int64_t nw = s1_int_add_slow(w, rows[j].w);
            s1_int_drop(w);
            s1_int_drop(rows[j].w);
            w = nw;
            j++;
        }
        if (w != 0) {
            int64_t rk = rows[i].k, va = rows[i].va, vb = rows[i].vb;
            uint32_t k_rc = (uint32_t)(rf & 1u);
            uint32_t va_rc = (uint32_t)((rf >> 1) & 1u);
            uint32_t vb_rc = (uint32_t)((rf >> 2) & 1u);
            s1_dup_elem(rk, k_rc);
            s1_dup_elem(va, va_rc);
            s1_dup_elem(vb, vb_rc);
            int64_t vp_mask = (int64_t)(va_rc | (vb_rc << 1));
            int64_t vp = s1_box_alloc(2, vp_mask);
            ((int64_t *)(uintptr_t)vp)[0] = va;
            ((int64_t *)(uintptr_t)vp)[1] = vb;
            int64_t tup_mask = 2LL | (int64_t)k_rc;
            int64_t tup = s1_box_alloc(3, tup_mask);
            ((int64_t *)(uintptr_t)tup)[0] = rk;
            ((int64_t *)(uintptr_t)tup)[1] = vp;
            ((int64_t *)(uintptr_t)tup)[2] = w;
            out = s1_arr_push_rc(out, tup, 1);
        }
        i = j;
    }
    free(rows);
    return out;
}

static int64_t s1_zset_join_wave_altneu(int64_t da, int64_t b_prev, int64_t a_cur, int64_t db) {
    S1JoinRow *rows = NULL;
    int64_t rlen = 0, rcap = 0;
    s1_zset_join_accum(da, b_prev, &rows, &rlen, &rcap);
    s1_zset_join_accum(a_cur, db, &rows, &rlen, &rcap);
    return s1_join_rows_to_arr(rows, rlen);
}

int64_t s1_zset_join(int64_t a_ptr, int64_t b_ptr) {
    S1JoinRow *rows = NULL;
    int64_t rlen = 0, rcap = 0;
    s1_zset_join_accum(a_ptr, b_ptr, &rows, &rlen, &rcap);
    return s1_join_rows_to_arr(rows, rlen);
}

int64_t s1_interval_from_range(int64_t lo, int64_t hi) {
    s1_int_dup(lo);
    s1_int_dup(hi);
    return s1_box_pair_rc(lo, hi, (int64_t)((S1_PAIR_HI_RANGE << 4) | S1_PAIR_NONE));
}
int64_t s1_interval_is_empty(int64_t iv_ptr) {
    if (!s1_is_live_rt_obj(iv_ptr)) return 1;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)iv_ptr);
    uint32_t k = s1_hdr_kind(h);
    if (s1_is_iset(h)) return ((const S1ISet *)(uintptr_t)iv_ptr)->len == 0 ? 1 : 0;
    if (k == S1_KIND_ARR) return ((const S1Arr *)(uintptr_t)iv_ptr)->len == 0 ? 1 : 0;
    if (k == S1_KIND_STR) return ((const S1Str *)(uintptr_t)iv_ptr)->len == 0 ? 1 : 0;
    if (k == S1_KIND_MAP_NODE) return s1_m_sz((const S1MapNode *)(uintptr_t)iv_ptr) == 0 ? 1 : 0;
    const int64_t *p = (const int64_t *)(uintptr_t)iv_ptr;
    return s1_scalar_cmp(p[0], p[1]) > 0 ? 1 : 0;
}
int64_t s1_interval_count(int64_t iv_ptr) {
    if (!s1_is_live_rt_obj(iv_ptr)) return 0;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)iv_ptr);
    if (s1_is_iset(h)) return s1_iset_card_ptr(iv_ptr);
    if (s1_hdr_kind(h) == S1_KIND_ARR) return ((const S1Arr *)(uintptr_t)iv_ptr)->len;
    const int64_t *p = (const int64_t *)(uintptr_t)iv_ptr;
    if (s1_scalar_cmp(p[0], p[1]) > 0) return 0;
    if (!s1_is_bi(p[0]) && !s1_is_bi(p[1])) {
        uint64_t span = (uint64_t)p[1] - (uint64_t)p[0];
        if (span < (uint64_t)INT64_MAX) return s1_bi_sanitize_i64((int64_t)(span + 1u));
    }
    int64_t diff = s1_int_sub_slow(p[1], p[0]);
    int64_t cnt = s1_int_add_slow(diff, 1);
    s1_int_drop(diff);
    return cnt;
}

/* Integer / Bitwise / Saturating Math Builtins */
static uint64_t s1_u64_gcd(uint64_t a, uint64_t b);
static int64_t s1_bi_abs_owned(int64_t x);
static int64_t s1_bi_gcd_owned(int64_t a, int64_t b);

int64_t s1_math_gcd(int64_t a, int64_t b) {
    if (s1_is_bi(a) || s1_is_bi(b)) return s1_bi_gcd_owned(a, b);
    uint64_t ua = a < 0 ? (uint64_t)(-(a + 1)) + 1u : (uint64_t)a;
    uint64_t ub = b < 0 ? (uint64_t)(-(b + 1)) + 1u : (uint64_t)b;
    uint64_t g = s1_u64_gcd(ua, ub);
    if (g > (uint64_t)INT64_MAX) {
        uint32_t limbs[2];
        limbs[0] = (uint32_t)(g & 0xFFFFFFFFULL);
        limbs[1] = (uint32_t)(g >> 32);
        return s1_bi_from_mag(1, limbs, 2u);
    }
    return s1_bi_sanitize_i64((int64_t)g);
}

int64_t s1_math_lcm(int64_t a, int64_t b) {
    if (s1_is_bi(a) || s1_is_bi(b)) {
        if (s1_int_cmp_slow(a, 0, 4) || s1_int_cmp_slow(b, 0, 4)) return 0;
        int64_t aa = s1_bi_abs_owned(a);
        int64_t ab = s1_bi_abs_owned(b);
        int64_t g = s1_bi_gcd_owned(aa, ab);
        int64_t q = s1_int_div_slow(aa, g);
        int64_t res = s1_int_mul_slow(q, ab);
        s1_int_drop(q);
        s1_int_drop(g);
        s1_int_drop(aa);
        s1_int_drop(ab);
        return res;
    }
    if (a == 0 || b == 0) return 0;
    uint64_t ua = a < 0 ? (uint64_t)(-(a + 1)) + 1u : (uint64_t)a;
    uint64_t ub = b < 0 ? (uint64_t)(-(b + 1)) + 1u : (uint64_t)b;
    uint64_t g = s1_u64_gcd(ua, ub);
    uint64_t q = ua / g;
    if (q <= (uint64_t)INT64_MAX / ub) return s1_bi_sanitize_i64((int64_t)(q * ub));
#if defined(__SIZEOF_INT128__)
    s1_u128 prod = (s1_u128)q * (s1_u128)ub;
    uint32_t limbs[4];
    uint32_t nlen = 0u;
    while (prod != 0) { limbs[nlen++] = (uint32_t)prod; prod >>= 32; }
    return s1_bi_from_mag(1, limbs, nlen);
#else
    uint32_t ql[2] = { (uint32_t)q, (uint32_t)(q >> 32) };
    uint32_t bl[2] = { (uint32_t)ub, (uint32_t)(ub >> 32) };
    int64_t bq = s1_bi_from_mag(1, ql, ql[1] != 0u ? 2u : 1u);
    int64_t bb = s1_bi_from_mag(1, bl, bl[1] != 0u ? 2u : 1u);
    int64_t res = s1_int_mul_slow(bq, bb);
    s1_int_drop(bq);
    s1_int_drop(bb);
    return res;
#endif
}

int64_t s1_math_factorial(int64_t n) {
    if (n <= 1) return 1;
    int64_t acc = 1;
    for (int64_t i = 2; i <= n; ++i) {
        int64_t next = s1_int_mul_slow(acc, i);
        s1_int_drop(acc);
        acc = next;
    }
    return acc;
}

int64_t s1_math_isqrt(int64_t n) {
    if (s1_is_bi(n)) {
        S1BiView v;
        s1_bi_view(n, &v);
        if (v.sign <= 0 || v.len == 0u) return 0;
        uint32_t top = v.limbs[v.len - 1u];
        int64_t nbits = (int64_t)(v.len - 1u) * 32 + (32 - __builtin_clz(top));
        int64_t x = s1_int_shl(1, (nbits + 1) / 2);
        for (;;) {
            int64_t q = s1_int_div_slow(n, x);
            int64_t s = s1_int_add_slow(x, q);
            s1_int_drop(q);
            int64_t nx = s1_int_shr(s, 1);
            s1_int_drop(s);
            if (s1_int_cmp_slow(nx, x, 13) != 0) { /* nx >= x (CC_GE) */
                s1_int_drop(nx);
                return x;
            }
            s1_int_drop(x);
            x = nx;
        }
    }
    if (n <= 0) return 0;
    uint64_t x = (uint64_t)n, r = 0u, bit = 1ULL << 62;
    while (bit > x) bit >>= 2;
    while (bit != 0u) {
        if (x >= r + bit) { x -= r + bit; r = (r >> 1) + bit; }
        else { r >>= 1; }
        bit >>= 2;
    }
    return (int64_t)r;
}

int64_t s1_math_iroot(int64_t k, int64_t n) {
    if (s1_is_bi(k) || s1_is_bi(n)) {
        if (s1_int_cmp_slow(k, 0, 14) || s1_int_cmp_slow(n, 0, 14)) return 0;
        if (s1_int_cmp_slow(k, 1, 4) || s1_int_cmp_slow(n, 1, 4)) {
            if (s1_is_bi(n)) { s1_int_dup(n); return n; }
            return s1_bi_sanitize_i64(n);
        }
        S1BiView vn;
        s1_bi_view(n, &vn);
        if (vn.sign <= 0 || vn.len == 0u) return 0;
        int64_t nbits = (int64_t)(vn.len - 1u) * 32 + (32 - __builtin_clz(vn.limbs[vn.len - 1u]));
        if (s1_is_bi(k) || k >= nbits) return 1;
        if (k == 2) return s1_math_isqrt(n);
        if (nbits <= k + (k >> 1)) return 2;
        if ((nbits + 1) / 2 <= k) {
            int64_t p3 = s1_int_pow(3, k);
            int ge3 = (s1_int_cmp_slow(n, p3, 13) != 0);
            s1_int_drop(p3);
            return ge3 ? 3 : 2;
        }
        int64_t km1 = k - 1;
        int64_t x = s1_int_shl(1, (nbits + km1) / k);
        for (;;) {
            int64_t p = s1_int_pow(x, km1);
            int64_t q = s1_int_div_slow(n, p);
            s1_int_drop(p);
            int64_t t = s1_int_mul_slow(km1, x);
            int64_t s = s1_int_add_slow(t, q);
            s1_int_drop(t);
            s1_int_drop(q);
            int64_t nx = s1_int_div_slow(s, k);
            s1_int_drop(s);
            if (s1_int_cmp_slow(nx, x, 13) != 0) {
                s1_int_drop(nx);
                return x;
            }
            s1_int_drop(x);
            x = nx;
        }
    }
    if (k <= 0 || n <= 0) return 0;
    if (k == 1 || n == 1) return s1_bi_sanitize_i64(n);
    if (k >= 63) return 1;
    if (k == 2) return s1_math_isqrt(n);
    uint64_t target = (uint64_t)n;
    uint64_t lo = 1u, hi = 1u;
    while (hi < target) {
        uint64_t p = 1u;
        int ov = 0;
        for (int64_t i = 0; i < k; ++i) {
            if (p > target / hi) { ov = 1; break; }
            p *= hi;
        }
        if (ov || p >= target) break;
        lo = hi;
        hi <<= 1;
    }
    uint64_t ans = lo;
    while (lo <= hi) {
        uint64_t mid = lo + ((hi - lo) >> 1);
        uint64_t p = 1u;
        int ov = 0;
        for (int64_t i = 0; i < k; ++i) {
            if (mid != 0u && p > target / mid) { ov = 1; break; }
            p *= mid;
        }
        if (!ov && p <= target) { ans = mid; lo = mid + 1u; }
        else { if (mid == 0u) break; hi = mid - 1u; }
    }
    return s1_bi_sanitize_i64((int64_t)ans);
}

int64_t s1_math_ilog2(int64_t n) {
    if (s1_is_bi(n)) {
        S1BiView v;
        s1_bi_view(n, &v);
        if (v.sign <= 0 || v.len == 0u) return 0;
        return (int64_t)(v.len - 1u) * 32 + (31 - __builtin_clz(v.limbs[v.len - 1u]));
    }
    if (n <= 1) return 0;
    return 63 - __builtin_clzll((uint64_t)n);
}

int64_t s1_math_ilog(int64_t base, int64_t n) {
    if (s1_is_bi(base) || s1_is_bi(n)) {
        if (s1_int_cmp_slow(base, 1, 14) || s1_int_cmp_slow(n, 1, 14)) return 0;
        int64_t cnt = 0;
        int64_t cur = n;
        int owned = 0;
        while (s1_int_cmp_slow(cur, base, 13) != 0) {
            int64_t nxt = s1_int_div_slow(cur, base);
            if (owned) s1_int_drop(cur);
            cur = nxt;
            owned = 1;
            cnt++;
        }
        if (owned) s1_int_drop(cur);
        return cnt;
    }
    if (base <= 1 || n <= 1) return 0;
    uint64_t ub = (uint64_t)base, un = (uint64_t)n;
    int64_t cnt = 0;
    while (un >= ub) { un /= ub; cnt++; }
    return cnt;
}

int64_t s1_f64_bits_round_i64(int64_t op, int64_t a_bits) {
    double x = s1_f64_from_bits(a_bits);
    double r = x;
    if (op == 0) r = s1_f64_floor(x);
    else if (op == 1) r = s1_f64_ceil(x);
    else if (op == 2) r = (x >= 0.0) ? s1_f64_floor(x) : s1_f64_ceil(x);
    else if (op == 4) r = s1_f64_round_away(x);
    else r = s1_f64_round(x);
    if (s1_f64_isnan(r)) return 0;
    if (s1_f64_isinf(r)) return s1_f64_signbit(r) ? INT64_MIN : INT64_MAX;
    if (r == -9223372036854775808.0) return INT64_MIN;
    if (r > -9223372036854775808.0 && r < 9223372036854775808.0) {
        return s1_bi_sanitize_i64((int64_t)r);
    }
    uint64_t u = s1_dbl_to_u64(r);
    int32_t sign = (u >> 63) ? -1 : 1;
    int exp = (int)((u >> 52) & 0x7FFu) - 1023;
    uint64_t mant = (1ULL << 52) | (u & ((1ULL << 52) - 1ULL));
    uint32_t shift = (uint32_t)(exp - 52);
    uint32_t wshift = shift >> 5;
    uint32_t bshift = shift & 31u;
    uint32_t limbs[36];
    memset(limbs, 0, sizeof(limbs));
    uint32_t m0 = (uint32_t)(mant & 0xFFFFFFFFULL);
    uint32_t m1 = (uint32_t)(mant >> 32);
    if (bshift == 0u) {
        limbs[wshift] = m0;
        limbs[wshift + 1u] = m1;
    } else {
        limbs[wshift] = m0 << bshift;
        limbs[wshift + 1u] = (m0 >> (32u - bshift)) | (m1 << bshift);
        limbs[wshift + 2u] = m1 >> (32u - bshift);
    }
    return s1_bi_from_mag(sign, limbs, wshift + 3u);
}

S1Word s1_f64_trunc_to_int(double x, int64_t not_finite_tag) {
    S1Word w;
    if (s1_f64_isnan(x) || s1_f64_isinf(x)) {
        w.tag = not_finite_tag;
        w.val = 0;
        return w;
    }
    w.tag = 0;
    w.val = s1_f64_bits_round_i64(2, s1_f64_to_bits(x));
    return w;
}

S1Word s1_f64_round_to_int(double x, int64_t not_finite_tag) {
    S1Word w;
    if (s1_f64_isnan(x) || s1_f64_isinf(x)) {
        w.tag = not_finite_tag;
        w.val = 0;
        return w;
    }
    w.tag = 0;
    w.val = s1_f64_bits_round_i64(3, s1_f64_to_bits(x));
    return w;
}

S1Word s1_f64_round_away_to_int(double x, int64_t not_finite_tag) {
    S1Word w;
    if (s1_f64_isnan(x) || s1_f64_isinf(x)) {
        w.tag = not_finite_tag;
        w.val = 0;
        return w;
    }
    w.tag = 0;
    w.val = s1_f64_bits_round_i64(4, s1_f64_to_bits(x));
    return w;
}

int64_t s1_math_clamp(int64_t x, int64_t lo, int64_t hi) {
    if (s1_is_bi(x) || s1_is_bi(lo) || s1_is_bi(hi)) {
        int64_t r = s1_int_cmp_slow(x, lo, 12) ? lo : (s1_int_cmp_slow(x, hi, 15) ? hi : x);
        if (s1_is_bi(r)) { s1_int_dup(r); return r; }
        return s1_bi_sanitize_i64(r);
    }
    return s1_bi_sanitize_i64(x < lo ? lo : (x > hi ? hi : x));
}

int64_t s1_math_sign(int64_t x) {
    S1BigInt *bi = s1_bi_lookup(x);
    if (bi != NULL) return (int64_t)bi->sign;
    return (x > 0) - (x < 0);
}

int64_t s1_math_abs_diff(int64_t a, int64_t b) {
    if (s1_is_bi(a) || s1_is_bi(b)) {
        return s1_int_cmp_slow(a, b, 13) ? s1_int_sub_slow(a, b) : s1_int_sub_slow(b, a);
    }
    return a >= b ? s1_int_sub_slow(a, b) : s1_int_sub_slow(b, a);
}

int64_t s1_math_is_even(int64_t x) {
    if (s1_is_bi(x)) { S1BiView v; s1_bi_view(x, &v); return (v.len == 0u || (v.limbs[0] & 1u) == 0u) ? 1 : 0; }
    return (x & 1) == 0 ? 1 : 0;
}
int64_t s1_math_is_odd(int64_t x) { return s1_math_is_even(x) ? 0 : 1; }
int64_t s1_bit_not(int64_t x) { return s1_is_bi(x) ? s1_int_sub_slow(-1, x) : s1_bi_sanitize_i64(~x); }
static void s1_alg_info(int64_t a_ptr, int *dim_out, int *is_f64_out, const int64_t **data_out);
int64_t s1_alg_unary(int64_t op, int64_t a_ptr);
int64_t s1_alg_binary(int64_t op, int64_t a_ptr, int64_t b_ptr);

int64_t s1_math_alg_div(int64_t a, int64_t b) {
    if (s1_is_live_heap_obj(a) && s1_is_live_heap_obj(b)) {
        int da = 0, ia = 0, db = 0, ib = 0;
        const int64_t *wa = NULL, *wb = NULL;
        s1_alg_info(a, &da, &ia, &wa);
        s1_alg_info(b, &db, &ib, &wb);
        if (da > 0 && ia && db == da && ib) return s1_alg_binary(6, a, b);
    }
    if (s1_int_cmp_slow(b, 0, 4)) return 0;
    return s1_int_div_slow(a, b);
}
int64_t s1_math_midpoint(int64_t a, int64_t b) {
    if (s1_is_bi(a) || s1_is_bi(b)) {
        int64_t s = s1_int_add_slow(a, b);
        int64_t r = s1_int_shr(s, 1);
        s1_int_drop(s);
        return r;
    }
    return s1_bi_sanitize_i64((a & b) + ((a ^ b) >> 1));
}

static int64_t s1_clamp_i64_owned(int64_t x) {
    if (!s1_is_bi(x)) return x;
    S1BigInt *bi = s1_bi_lookup(x);
    int64_t res;
    if (bi == NULL) return x;
    int64_t iv = 0;
    if (s1_bi_fits_i64(bi, &iv)) {
        res = s1_bi_sanitize_i64(iv);
    } else {
        res = bi->sign < 0 ? INT64_MIN : INT64_MAX;
    }
    s1_int_drop(x);
    return res;
}

int64_t s1_math_sat_add(int64_t a, int64_t b) {
    if (s1_is_bi(a) || s1_is_bi(b)) {
        return s1_clamp_i64_owned(s1_int_add_slow(a, b));
    }
    if (b > 0 && a > INT64_MAX - b) return INT64_MAX;
    if (b < 0 && a < INT64_MIN - b) return INT64_MIN;
    return s1_bi_sanitize_i64(a + b);
}

int64_t s1_math_sat_sub(int64_t a, int64_t b) {
    if (s1_is_bi(a) || s1_is_bi(b)) return s1_int_cmp_slow(a, b, 15) ? s1_int_sub_slow(a, b) : 0;
    return a > b ? s1_int_sub_slow(a, b) : 0;
}

int64_t s1_math_sat_mul(int64_t a, int64_t b) {
    if (s1_is_bi(a) || s1_is_bi(b)) {
        return s1_clamp_i64_owned(s1_int_mul_slow(a, b));
    }
#if defined(__SIZEOF_INT128__)
    s1_i128 p = (s1_i128)a * (s1_i128)b;
    if (p > (s1_i128)INT64_MAX) return INT64_MAX;
    if (p < (s1_i128)INT64_MIN) return INT64_MIN;
    return s1_bi_sanitize_i64((int64_t)p);
#else
    if (a == 0 || b == 0) return 0;
    if (a > 0) {
        if (b > 0) return (a > INT64_MAX / b) ? INT64_MAX : s1_bi_sanitize_i64(a * b);
        return (b < INT64_MIN / a) ? INT64_MIN : s1_bi_sanitize_i64(a * b);
    }
    if (b > 0) return (a < INT64_MIN / b) ? INT64_MIN : s1_bi_sanitize_i64(a * b);
    return (a < INT64_MAX / b) ? INT64_MAX : s1_bi_sanitize_i64(a * b);
#endif
}

/* IEEE-754 Float Bit-Pattern Operations: exact 0-ULP restoring binary sqrt (zero <math.h> / -lm). */
static double s1_f64_sqrt_impl(double x) {
    if (x < 0.0) return s1_f64_qnan();
    if (x == 0.0 || x != x) return x;
    uint64_t u = (uint64_t)s1_f64_to_bits(x);
    if ((u >> 52) == 0x7FFu) return x;
    int exp = (int)((u >> 52) & 0x7FFu) - 1023;
    uint64_t mant = u & 0x000FFFFFFFFFFFFFULL;
    if (exp == -1023) {
        int lz = __builtin_clzll(mant) - 11;
        mant <<= lz;
        exp = -1022 - lz;
    } else {
        mant |= (1ULL << 52);
    }
    if ((exp & 1) != 0) {
        mant <<= 1;
        exp -= 1;
    }
    int res_exp = exp >> 1;
    /* Restoring binary sqrt computing 54-bit q = floor(sqrt(mant * 2^54)). */
    uint64_t q = 0ULL;
    uint64_t s = 0ULL;
    uint64_t rem = mant << 1;
    for (uint64_t r = 1ULL << 53; r != 0ULL; r >>= 1) {
        uint64_t t = s + r;
        if (rem >= t) {
            rem -= t;
            s += r << 1;
            q += r;
        }
        rem <<= 1;
    }
    /* Exact RNE: q is never an exact odd midpoint because (odd)^2 != mant * 2^54. */
    uint64_t sig = (q >> 1) + (q & 1ULL);
    uint64_t out_u = ((uint64_t)(res_exp + 1023) << 52) | (sig & 0x000FFFFFFFFFFFFFULL);
    return s1_f64_from_bits((int64_t)out_u);
}

static double s1_f64_to_lowfloat(double x, int exp_bits, int mant_bits) {
    uint64_t u = (uint64_t)s1_f64_to_bits(x);
    uint64_t sign = u & (1ULL << 63);
    int exp64 = (int)((u >> 52) & 0x7FFu);
    uint64_t frac64 = u & ((1ULL << 52) - 1u);
    if (exp64 == 0x7FF || (exp64 == 0 && frac64 == 0u)) return x;
    int e;
    uint64_t sig;
    if (exp64 != 0) {
        e = exp64 - 1023;
        sig = (1ULL << 52) | frac64;
    } else {
        int lz = __builtin_clzll(frac64) - 11;
        e = -1022 - lz;
        sig = frac64 << lz;
    }
    int bias = (1 << (exp_bits - 1)) - 1;
    int max_e = bias;
    int min_e = 1 - bias;
    int shift = 52 - mant_bits;
    if (e < min_e) {
        int sub_shift = shift + (min_e - e);
        if (sub_shift > 53) return s1_f64_from_bits((int64_t)sign);
        uint64_t q;
        if (sub_shift == 53) {
            q = (sig > (1ULL << 52)) ? 1u : 0u;
        } else {
            q = sig >> sub_shift;
            uint64_t rem = sig & ((1ULL << sub_shift) - 1u);
            uint64_t half = 1ULL << (sub_shift - 1);
            if (rem > half || (rem == half && (q & 1u))) q++;
        }
        if (q == 0u) return s1_f64_from_bits((int64_t)sign);
        int b = 63 - __builtin_clzll(q);
        int fe = (min_e - mant_bits) + b;
        uint64_t ff = (q << (52 - b)) & ((1ULL << 52) - 1u);
        return s1_f64_from_bits((int64_t)(sign | ((uint64_t)(fe + 1023) << 52) | ff));
    }
    uint64_t q = sig >> shift;
    uint64_t rem = sig & ((1ULL << shift) - 1u);
    uint64_t half = 1ULL << (shift - 1);
    if (rem > half || (rem == half && (q & 1u))) q++;
    if (q == (1ULL << (mant_bits + 1))) { q >>= 1; e++; }
    if (e > max_e) return s1_f64_from_bits((int64_t)(sign | (0x7FFULL << 52)));
    uint64_t ff = (q & ((1ULL << mant_bits) - 1u)) << shift;
    return s1_f64_from_bits((int64_t)(sign | ((uint64_t)(e + 1023) << 52) | ff));
}

static void s1_lowfloat_params(int64_t uop, int *exp_bits, int *mant_bits) {
    if (uop == 16) { *exp_bits = 5; *mant_bits = 10; }        /* f16 */
    else if (uop == 17) { *exp_bits = 8; *mant_bits = 7; }    /* bf16 */
    else if (uop == 18) { *exp_bits = 8; *mant_bits = 10; }   /* tf32 */
    else if (uop == 14) { *exp_bits = 8; *mant_bits = 23; }   /* f32 */
    else { *exp_bits = 11; *mant_bits = 52; }                 /* f64 / f128 */
}

double s1_int_to_lowfloat(int64_t iv, int64_t uop) {
    int exp_bits = 11, mant_bits = 52;
    s1_lowfloat_params(uop, &exp_bits, &mant_bits);
    if (mant_bits == 52 && !s1_is_bi(iv)) return (double)iv;
    S1BiView v;
    s1_bi_view(iv, &v);
    while (v.len > 0u && v.limbs[v.len - 1u] == 0u) v.len -= 1u;
    if (v.sign == 0 || v.len == 0u) return 0.0;
    int bias = (1 << (exp_bits - 1)) - 1;
    uint64_t sign = v.sign < 0 ? (1ULL << 63) : 0ULL;
    if (v.len > 64u) return s1_f64_from_bits((int64_t)(sign | (0x7FFULL << 52)));
    int top_bit = (int)(v.len - 1u) * 32 + (31 - __builtin_clz(v.limbs[v.len - 1u]));
    if (top_bit > bias) return s1_f64_from_bits((int64_t)(sign | (0x7FFULL << 52)));
    int need = mant_bits + 1;
    uint64_t q = 0u;
    int round_bit = 0, sticky = 0;
    for (int i = 0; i < need; ++i) {
        int bpos = top_bit - i;
        uint64_t bit = 0u;
        if (bpos >= 0) bit = (v.limbs[(uint32_t)bpos >> 5] >> (bpos & 31)) & 1u;
        q = (q << 1) | bit;
    }
    int rpos = top_bit - need;
    if (rpos >= 0) {
        round_bit = (int)((v.limbs[(uint32_t)rpos >> 5] >> (rpos & 31)) & 1u);
        for (int bpos = rpos - 1; bpos >= 0; --bpos) {
            if ((v.limbs[(uint32_t)bpos >> 5] >> (bpos & 31)) & 1u) { sticky = 1; break; }
        }
    }
    if (round_bit && (sticky || (q & 1u))) q++;
    int e = top_bit;
    if (q == (1ULL << need)) { q >>= 1; e++; }
    if (e > bias) return s1_f64_from_bits((int64_t)(sign | (0x7FFULL << 52)));
    uint64_t ff = (q & ((1ULL << mant_bits) - 1u)) << (52 - mant_bits);
    return s1_f64_from_bits((int64_t)(sign | ((uint64_t)(e + 1023) << 52) | ff));
}

int64_t s1_f64_bits_unary(int64_t op, int64_t x_bits) {
    if (op == 13 && s1_is_live_heap_obj(x_bits)) {
        int d = 0, isf = 0; const int64_t *wa = NULL;
        s1_alg_info(x_bits, &d, &isf, &wa);
        if (d > 0 && isf) return s1_alg_unary(3, x_bits);
    }
    double x = s1_f64_from_bits(x_bits);
    double r = x;
    switch (op) {
        case 0: r = s1_f64_fabs_bits(x); break;                 /* fabs (clears sign bit on -0.0) */
        case 1: r = s1_f64_sin(x); break;                       /* sin */
        case 2: r = s1_f64_cos(x); break;                       /* cos */
        case 3: r = s1_f64_tan(x); break;                       /* tan */
        case 4: r = s1_f64_exp(x); break;                       /* exp */
        case 5: r = s1_f64_log(x); break;                       /* log */
        case 6: r = s1_f64_sqrt_impl(x); break;                 /* sqrt */
        case 7: r = s1_f64_floor(x); break;                     /* floor */
        case 8: r = s1_f64_ceil(x); break;                      /* ceil */
        case 9: r = s1_f64_round(x); break;                     /* round */
        case 10: r = s1_f64_expm1(x); break;                    /* expm1 */
        case 11: r = s1_f64_log1p(x); break;                    /* log1p */
        case 12: r = (x == 0.0 || s1_f64_isnan(x)) ? x : ((x > 0.0) ? s1_f64_floor(x) : s1_f64_ceil(x)); break;
        case 13: r = 1.0 / x; break;                                     /* inv (IEEE-754: 1/+0 = +inf) */
        case 14: { float f = (float)x; r = (double)f; break; }  /* f32 */
        case 15: r = s1_f64_round(x); break;                    /* round_even */
        case 16: r = s1_f64_to_lowfloat(x, 5, 10); break;       /* f16 */
        case 17: r = s1_f64_to_lowfloat(x, 8, 7); break;        /* bf16 */
        case 18: r = s1_f64_to_lowfloat(x, 8, 10); break;       /* tf32 */
        case 19: r = x; break;                                  /* f128 */
        default: r = x; break;
    }
    return s1_f64_to_bits(r);
}

int64_t s1_f64_bits_binary(int64_t op, int64_t a_bits, int64_t b_bits) {
    double a = s1_f64_from_bits(a_bits), b = s1_f64_from_bits(b_bits), r = a;
    switch (op) {
        case 0: r = s1_f64_pow(a, b); break;                    /* pow */
        case 1: {                                               /* copysign */
            uint64_t ua = s1_int_to_u64_bits(a_bits), ub = s1_int_to_u64_bits(b_bits);
            if ((ua & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) {
                return (int64_t)0x7FF8000000000000ULL;
            }
            if ((ub & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) {
                ub = 0x7FF8000000000000ULL;
            }
            return (int64_t)((ua & ~(1ULL << 63)) | (ub & (1ULL << 63)));
        }
        case 2: r = s1_f64_min(a, b); break;                    /* min_ieee (IEEE 754-2019 minimum) */
        case 3: r = s1_f64_max(a, b); break;                    /* max_ieee (IEEE 754-2019 maximum) */
        default: r = a; break;
    }
    return s1_f64_to_bits(r);
}

/* Wire-Format & Text Codec Helpers (exact arbitrary-precision BigInt support) */
int64_t s1_bin_zigzag_encode(int64_t x) {
    if (!s1_is_bi(x) && x >= -(1LL << 62) && x < (1LL << 62)) {
        uint64_t ux = (uint64_t)x;
        return s1_bi_sanitize_i64((int64_t)((ux << 1) ^ (uint64_t)(x >> 63)));
    }
    if (s1_scalar_cmp(x, 0) >= 0) {
        return s1_int_shl(x, 1);
    }
    int64_t nx = s1_int_neg_slow(x);
    int64_t sh = s1_int_shl(nx, 1);
    s1_int_drop(nx);
    int64_t res = s1_int_sub_slow(sh, 1);
    s1_int_drop(sh);
    return res;
}

int64_t s1_bin_zigzag_decode(int64_t x) {
    if (!s1_is_bi(x) && x >= 0) {
        uint64_t u = (uint64_t)x;
        return s1_bi_sanitize_i64((int64_t)((u >> 1) ^ (uint64_t)(-(int64_t)(u & 1u))));
    }
    int64_t half = s1_int_shr(x, 1);
    if (s1_math_is_odd(x)) {
        int64_t neg = s1_int_neg_slow(half);
        s1_int_drop(half);
        int64_t res = s1_int_sub_slow(neg, 1);
        s1_int_drop(neg);
        return res;
    }
    return half;
}

int64_t s1_bin_uleb128_size(int64_t x) {
    if (s1_is_bi(x)) {
        S1BiView v;
        s1_bi_view(x, &v);
        if (v.sign < 0) return -1;
        if (v.sign == 0 || v.len == 0u) return 1;
        int64_t bits = (int64_t)(v.len - 1u) * 32 + (32 - __builtin_clz(v.limbs[v.len - 1u]));
        return (bits + 6) / 7;
    }
    if (x < 0) return -1;
    uint64_t u = (uint64_t)x;
    int64_t n = 1;
    while (u >= 0x80u) { u >>= 7; n += 1; }
    return n;
}

int64_t s1_text_escape_needed(int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    for (int64_t i = 0; i < s->len; ++i) {
        uint8_t c = s->bytes[i];
        if (c < 0x20u || c == '"' || c == '\\') return 1;
    }
    return 0;
}

int64_t s1_text_csv_needs_quote(int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    for (int64_t i = 0; i < s->len; ++i) {
        uint8_t c = s->bytes[i];
        if (c == ',' || c == '"' || c == '\n' || c == '\r') return 1;
    }
    return 0;
}

int64_t s1_text_tsv_forbidden_strict(int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    for (int64_t i = 0; i < s->len; ++i) {
        uint8_t c = s->bytes[i];
        if (c == '\t' || c == '\n' || c == '\r') return 1;
    }
    return 0;
}

int64_t s1_text_tsv_needs_escape(int64_t s_ptr) {
    const S1Str *s = s1_as_str(s_ptr);
    for (int64_t i = 0; i < s->len; ++i) {
        uint8_t c = s->bytes[i];
        if (c == '\t' || c == '\n' || c == '\r' || c == '\\') return 1;
    }
    return 0;
}

static inline uint8_t s1_int_low_u8(int64_t x) {
    if (s1_is_bi(x)) {
        S1BiView v;
        s1_bi_view(x, &v);
        if (v.len == 0u || v.sign == 0) return 0u;
        uint32_t lo = v.limbs[0];
        return (uint8_t)((v.sign < 0 ? (0u - lo) : lo) & 0xFFu);
    }
    return (uint8_t)((uint64_t)x & 0xFFu);
}

int64_t s1_byte_to_hex(int64_t b) {
    static const char HEX[] = "0123456789abcdef";
    uint8_t u = s1_int_low_u8(b);
    S1Str *s = s1_str_alloc_ascii(2);
    s->bytes[0] = (uint8_t)HEX[u >> 4];
    s->bytes[1] = (uint8_t)HEX[u & 0x0Fu];
    return (int64_t)(uintptr_t)s;
}

int64_t s1_hex_nibble(int64_t n) {
    static const char HEX[] = "0123456789abcdef";
    S1Str *s = s1_str_alloc_ascii(1);
    s->bytes[0] = (uint8_t)HEX[s1_int_low_u8(n) & 0x0Fu];
    return (int64_t)(uintptr_t)s;
}

int64_t s1_hex_nibble_upper(int64_t n) {
    static const char HEX[] = "0123456789ABCDEF";
    S1Str *s = s1_str_alloc_ascii(1);
    s->bytes[0] = (uint8_t)HEX[s1_int_low_u8(n) & 0x0Fu];
    return (int64_t)(uintptr_t)s;
}

int64_t s1_bytes_to_hex(int64_t bs_ptr) {
    static const char HEX[] = "0123456789abcdef";
    const S1Str *bs = s1_as_str(bs_ptr);
    if (bs->len <= 0) return s1_str_empty();
    S1Str *out = s1_str_alloc_ascii(bs->len * 2);
    for (int64_t i = 0; i < bs->len; ++i) {
        uint8_t u = bs->bytes[i];
        out->bytes[2 * i] = (uint8_t)HEX[u >> 4];
        out->bytes[2 * i + 1] = (uint8_t)HEX[u & 0x0Fu];
    }
    return (int64_t)(uintptr_t)out;
}

int64_t s1_codec_desc(int64_t tag, int64_t a0) { return s1_box_pair_rc(tag, a0, S1_PAIR_NONE); }
int64_t s1_codec_then(int64_t c0, int64_t c1) {
    if (s1_is_heap_ptr(c0)) s1_rc_dup(c0);
    if (s1_is_heap_ptr(c1)) s1_rc_dup(c1);
    return s1_box_pair_rc(c0, c1, S1_PAIR_BOTH_RC);
}
int64_t s1_codec_apply(int64_t codec, int64_t val) {
    (void)codec;
    (void)val;
    s1_rt_fatal("s1_codec_apply", "grammar/binary codec application is not supported in compiled programs");
    return s1_str_empty();
}

int64_t s1_linalg_dot(int64_t a_ptr, int64_t b_ptr) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    const S1Arr *b = b_ptr != 0 ? (const S1Arr *)(uintptr_t)b_ptr : g_empty_arr_ptr;
    int64_t n = a->len < b->len ? a->len : b->len;
    double acc = 0.0;
    for (int64_t i = 0; i < n; ++i) {
        acc += s1_f64_from_bits(s1_arr_at(a, i)) * s1_f64_from_bits(s1_arr_at(b, i));
    }
    return s1_f64_to_bits(acc);
}

int64_t s1_linalg_norm2(int64_t a_ptr) {
    const S1Arr *a = a_ptr != 0 ? (const S1Arr *)(uintptr_t)a_ptr : g_empty_arr_ptr;
    double scale = 0.0;
    double ssq = 1.0;
    int has_nan = 0;
    for (int64_t i = 0; i < a->len; ++i) {
        double v = s1_f64_from_bits(s1_arr_at(a, i));
        if (v != v) { has_nan = 1; continue; }
        double av = v < 0.0 ? -v : v;
        if (av == s1_f64_pos_inf()) return s1_f64_to_bits(s1_f64_pos_inf());
        if (av > 0.0) {
            if (scale < av) {
                double r = scale / av;
                ssq = 1.0 + ssq * (r * r);
                scale = av;
            } else {
                double r = av / scale;
                ssq += r * r;
            }
        }
    }
    if (has_nan) return s1_f64_to_bits(s1_f64_qnan());
    if (scale == 0.0) return s1_f64_to_bits(0.0);
    return s1_f64_to_bits(scale * s1_f64_sqrt_impl(ssq));
}

int64_t s1_rt_pair(int64_t a, int64_t b) {
    if (g_s1_bigint_active != 0) {
        s1_int_dup(a);
        s1_int_dup(b);
    }
    return s1_box_pair_rc(a, b, S1_PAIR_NONE);
}
int64_t s1_rt_triple(int64_t a, int64_t b, int64_t c) {
    if (g_s1_bigint_active != 0) {
        s1_int_dup(a);
        s1_int_dup(b);
        s1_int_dup(c);
    }
    int64_t p = s1_box_alloc(3, 0);
    int64_t *w = (int64_t *)(uintptr_t)p;
    w[0] = a; w[1] = b; w[2] = c;
    return p;
}

int64_t s1_flush_stdout(void) {
    if (fflush(stdout) != 0) {
        g_s1_last_io_errno = errno;
        return -1;
    }
    if (ferror(stdout)) {
        g_s1_last_io_errno = EIO;
        clearerr(stdout);
        return -1;
    }
    g_s1_last_io_errno = 0;
    return 0;
}
S1Word s1_read_line_word(int64_t eof_tag, int64_t perm_tag, int64_t utf8_tag, int64_t io_tag) {
    size_t cap = 256u;
    size_t len = 0u;
    uint8_t *line = (uint8_t *)malloc(cap);
    if (line == NULL) s1_oom_abort("s1_read_line_word");
    int got_any = 0;
    for (;;) {
        if (g_s1_stdin_pos == g_s1_stdin_end) {
            int64_t nr;
            for (;;) {
                nr = s1_os_read_fd(0, g_s1_stdin_buf, sizeof(g_s1_stdin_buf));
                if (nr < 0 && errno == EINTR) continue;
                break;
            }
            if (nr < 0) {
                int e = errno;
                g_s1_last_io_errno = e;
                free(line);
                S1Word w = {(e == EACCES || e == EPERM) ? perm_tag : io_tag, 0};
                return w;
            }
            if (nr == 0) break;
            g_s1_stdin_pos = 0u;
            g_s1_stdin_end = (size_t)nr;
        }
        got_any = 1;
        size_t avail = g_s1_stdin_end - g_s1_stdin_pos;
        const uint8_t *base = g_s1_stdin_buf + g_s1_stdin_pos;
        const uint8_t *nl = (const uint8_t *)memchr(base, '\n', avail);
        size_t take = nl != NULL ? (size_t)(nl - base) : avail;
        if (take > 0u) {
            if (len > SIZE_MAX - take) { free(line); s1_oom_abort("s1_read_line_word"); }
            if (len + take > cap) {
                size_t ncap = cap;
                while (ncap < len + take) {
                    if (ncap > SIZE_MAX / 2u) { ncap = len + take; break; }
                    ncap *= 2u;
                }
                uint8_t *nline = (uint8_t *)realloc(line, ncap);
                if (nline == NULL) { free(line); s1_oom_abort("s1_read_line_word"); }
                line = nline;
                cap = ncap;
            }
            memcpy(line + len, base, take);
            len += take;
        }
        if (nl != NULL) {
            g_s1_stdin_pos += take + 1u;
            break;
        }
        g_s1_stdin_pos = g_s1_stdin_end;
    }
    if (!got_any) {
        g_s1_last_io_errno = 0;
        free(line);
        S1Word w = {eof_tag, 0};
        return w;
    }
    if (len > 0u && line[len - 1u] == '\r') len -= 1u;
    if (len == 0u) {
        g_s1_last_io_errno = 0;
        free(line);
        S1Word w = {0, s1_str_empty()};
        return w;
    }
    if (len > (size_t)INT64_MAX) { free(line); s1_oom_abort("s1_read_line_word"); }
    int u8 = s1_valid_utf8(line, (int64_t)len);
    if (u8 == 0) {
        g_s1_last_io_errno = EILSEQ;
        free(line);
        S1Word w = {utf8_tag, 0};
        return w;
    }
    S1Str *s = (u8 == 2) ? s1_str_alloc_ascii((int64_t)len) : s1_str_alloc((int64_t)len);
    memcpy(s->bytes, line, len);
    free(line);
    g_s1_last_io_errno = 0;
    S1Word w = {0, (int64_t)(uintptr_t)s};
    return w;
}
int64_t s1_read_line(void) {
    S1Word w = s1_read_line_word(1, 2, 3, 4);
    return w.tag == 0 ? w.val : s1_str_empty();
}
int64_t s1_io_read_file(int64_t path_ptr) {
    S1Word w = s1_fs_read_file(path_ptr, 1, 2, 3, 4);
    return w.tag == 0 ? w.val : s1_str_empty();
}
int64_t s1_io_write_file(int64_t path_ptr, int64_t data_ptr) {
    S1Word w = s1_fs_write_file(path_ptr, data_ptr, 1, 2, 3);
    return w.tag == 0 ? 1 : 0;
}
int64_t s1_ad_eval(int64_t fn_or_val, int64_t arg0) {
    if (s1_is_heap_ptr(fn_or_val)) {
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)fn_or_val);
        if (s1_hdr_kind(h) == S1_KIND_PAIR) {
            return s1_dyn_call1(fn_or_val, arg0);
        }
    }
    return fn_or_val;
}

int64_t s1_ad_eval_rc(int64_t fn_ptr, int64_t arg0, int64_t arg0_is_rc) {
    if (!s1_is_live_heap_obj(fn_ptr)) return fn_ptr;
    s1_dup_elem(arg0, arg0_is_rc != 0 ? 1u : 0u);
    return s1_dyn_call1(fn_ptr, arg0);
}

int64_t s1_map_new(void) { return 0; }

int64_t s1_str_first_cp(int64_t sp) {
    if (!sp) return 0;
    const S1Str *s = (const S1Str *)(uintptr_t)sp;
    if (s->len <= 0) return 0;
    uint8_t b0 = s->bytes[0];
    if (b0 < 0x80u) return (int64_t)b0;
    if ((b0 & 0xE0u) == 0xC0u && s->len >= 2) {
        return (int64_t)(((uint32_t)(b0 & 0x1Fu) << 6) | (uint32_t)(s->bytes[1] & 0x3Fu));
    }
    if ((b0 & 0xF0u) == 0xE0u && s->len >= 3) {
        return (int64_t)(((uint32_t)(b0 & 0x0Fu) << 12) | ((uint32_t)(s->bytes[1] & 0x3Fu) << 6) |
                         (uint32_t)(s->bytes[2] & 0x3Fu));
    }
    if ((b0 & 0xF8u) == 0xF0u && s->len >= 4) {
        return (int64_t)(((uint32_t)(b0 & 0x07u) << 18) | ((uint32_t)(s->bytes[1] & 0x3Fu) << 12) |
                         ((uint32_t)(s->bytes[2] & 0x3Fu) << 6) | (uint32_t)(s->bytes[3] & 0x3Fu));
    }
    return (int64_t)b0;
}

static uint64_t s1_int_to_u64_bits(int64_t v) {
    S1BigInt *bi = s1_bi_lookup(v);
    if (bi == NULL) return (uint64_t)v;
    uint64_t mag = (bi->len >= 1u ? (uint64_t)bi->limbs[0] : 0ULL)
                 | (bi->len >= 2u ? ((uint64_t)bi->limbs[1] << 32) : 0ULL);
    return bi->sign < 0 ? (0ULL - mag) : mag;
}

int64_t s1_any_len(int64_t p) {
    if (__builtin_expect(p == 0 || !s1_is_live_rt_obj(p), 0)) return 0;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)p);
    uint32_t kind = s1_hdr_kind(h);
    if (__builtin_expect(kind <= S1_KIND_ARR, 1)) return *(const int64_t *)(uintptr_t)p;
    if (kind == S1_KIND_MAP_NODE) return s1_map_len(p);
    if (kind == S1_KIND_PAIR) return 2;
    return 0;
}

#define S1_RANGE_OPEN_LO 1LL
#define S1_RANGE_OPEN_HI 2LL
#define S1_RANGE_TBL_FLAGGED (1ULL << 62)

static int64_t s1_int_in_ranges_flagged_impl(int64_t v, const int64_t *entries, int64_t n) {
    if (n <= 0) return 0;
    if (s1_is_bi(v)) {
        S1BigInt *bi = s1_bi_lookup(v);
        int64_t iv = 0;
        if (bi != NULL && s1_bi_fits_i64(bi, &iv)) {
            for (int64_t i = 0; i < n; ++i) {
                int64_t lo = entries[i * 3], hi = entries[i * 3 + 1], fl = entries[i * 3 + 2];
                int lo_ok = ((fl & S1_RANGE_OPEN_LO) != 0) || (iv >= lo);
                int hi_ok = ((fl & S1_RANGE_OPEN_HI) != 0) || (iv <= hi);
                if (lo_ok && hi_ok) return 1;
            }
            return 0;
        }
        int neg = (bi != NULL && bi->sign < 0);
        for (int64_t i = 0; i < n; ++i) {
            int64_t fl = entries[i * 3 + 2];
            if (neg && (fl & S1_RANGE_OPEN_LO) != 0) return 1;
            if (!neg && (fl & S1_RANGE_OPEN_HI) != 0) return 1;
        }
        return 0;
    }
    for (int64_t i = 0; i < n; ++i) {
        int64_t lo = entries[i * 3], hi = entries[i * 3 + 1], fl = entries[i * 3 + 2];
        int lo_ok = ((fl & S1_RANGE_OPEN_LO) != 0) || (v >= lo);
        int hi_ok = ((fl & S1_RANGE_OPEN_HI) != 0) || (v <= hi);
        if (lo_ok && hi_ok) return 1;
    }
    return 0;
}

int64_t s1_int_in_ranges_flagged(int64_t v, int64_t tbl_ptr) {
    if (tbl_ptr == 0) return 0;
    const int64_t *t = (const int64_t *)(uintptr_t)tbl_ptr;
    if (t[0] <= 0) return 0;
    int64_t n = (int64_t)((uint64_t)t[0] & ~S1_RANGE_TBL_FLAGGED);
    return s1_int_in_ranges_flagged_impl(v, t + 1, n);
}

int64_t s1_int_in_ranges(int64_t v, int64_t tbl_ptr) {
    if (tbl_ptr == 0) return 0;
    const int64_t *t = (const int64_t *)(uintptr_t)tbl_ptr;
    if (t[0] <= 0) return 0;
    uint64_t hdr = (uint64_t)t[0];
    if ((hdr & S1_RANGE_TBL_FLAGGED) != 0ULL) {
        int64_t n = (int64_t)(hdr & ~S1_RANGE_TBL_FLAGGED);
        return s1_int_in_ranges_flagged_impl(v, t + 1, n);
    }
    int64_t n = t[0];
    if (s1_is_bi(v)) {
        S1BigInt *bi = s1_bi_lookup(v);
        int64_t iv = 0;
        if (bi != NULL && s1_bi_fits_i64(bi, &iv)) {
            for (int64_t i = 0; i < n; ++i) {
                int64_t lo = t[1 + i * 2], hi = t[2 + i * 2];
                if (iv >= lo && iv <= hi) return 1;
            }
        }
        return 0;
    }
    for (int64_t i = 0; i < n; ++i) {
        int64_t lo = t[1 + i * 2], hi = t[2 + i * 2];
        if (v >= lo && v <= hi) return 1;
    }
    return 0;
}

int64_t s1_iset_interval_count(int64_t p) {
    if (p == 0 || !s1_is_heap_ptr(p)) return 0;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)p);
    if (s1_hdr_kind(h) == S1_KIND_STR && s1_hdr_aux(h) == S1_AUX_ISET) {
        return ((const S1ISet *)(uintptr_t)p)->len;
    }
    return s1_map_len(p);
}

int64_t s1_iset_len(int64_t p) {
    if (p == 0 || !s1_is_live_rt_obj(p)) return 0;
    if (s1_rt_strict_on()) {
        s1_strict_audit_ptr(p, "s1_iset_len");
        const S1RcHdr *sh = s1_chdr((const void *)(uintptr_t)p);
        if (!s1_is_iset(sh) && s1_hdr_kind(sh) != S1_KIND_MAP_NODE) {
            s1_strict_trap("s1_iset_len", "unexpected kind in s1_iset_len", (uintptr_t)p, (uint64_t)s1_hdr_kind(sh));
        }
    }
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)p);
    if (s1_is_iset(h)) return s1_iset_card_ptr(p);
    if (s1_hdr_kind(h) == S1_KIND_MAP_NODE) return s1_m_sz((const S1MapNode *)(uintptr_t)p);
    return 0;
}

int64_t s1_bool_to_str(int64_t b) {
    return s1_str_from_cstr(b != 0 ? "true" : "false");
}

int64_t s1_rat_to_str(int64_t r_ptr) {
    if (!s1_is_heap_ptr(r_ptr)) return s1_int_to_dec(r_ptr);
    const S1Rat *r = (const S1Rat *)(uintptr_t)r_ptr;
    int64_t ns = s1_int_to_dec(r->num);
    if (r->den == 1) return ns;
    int64_t sl = s1_str_from_cstr("/");
    int64_t ds = s1_int_to_dec(r->den);
    int64_t t1 = s1_str_concat(ns, sl);
    int64_t out = s1_str_concat(t1, ds);
    s1_rc_drop(ns); s1_rc_drop(sl); s1_rc_drop(ds); s1_rc_drop(t1);
    return out;
}

int64_t s1_range_to_arr(int64_t r_ptr) {
    int64_t out = s1_arr_empty();
    if (!s1_is_heap_ptr(r_ptr)) return out;
    const int64_t *p = (const int64_t *)(uintptr_t)r_ptr;
    int64_t lo = p[0], hi = p[1];
    if (hi < lo) return out;
    uint64_t span = (uint64_t)hi - (uint64_t)lo;
    if (span > 10000000ULL) span = 10000000ULL;
    for (uint64_t k = 0u; k <= span; ++k) {
        out = s1_arr_push_rc(out, (int64_t)((uint64_t)lo + k), 0);
    }
    return out;
}

int64_t s1_str_from_any(int64_t v) {
    if (v != 0 && s1_is_heap_ptr(v)) {
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)v);
        if (s1_hdr_kind(h) == S1_KIND_STR && s1_hdr_aux(h) == 0u) {
            s1_rc_dup(v);
            return v;
        }
    }
    return s1_str_empty();
}

static void s1_alg_info(int64_t a_ptr, int *dim_out, int *is_f64_out, const int64_t **data_out) {
    *dim_out = 0; *is_f64_out = 0; *data_out = NULL;
    if (a_ptr == 0 || !s1_is_heap_ptr(a_ptr)) return;
    const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)a_ptr);
    uint32_t k = s1_hdr_kind(h);
    if (k == S1_KIND_BOX) {
        int64_t nw = (int64_t)s1_hdr_aux(h);
        const int64_t *w = (const int64_t *)(uintptr_t)a_ptr;
        int64_t hdr = nw > 0 ? w[0] : 0;
        int d = (int)(hdr & 15);
        if ((d == 2 || d == 4 || d == 8) && nw == d + 1 && (hdr == d || hdr == (16 + d))) {
            *dim_out = d;
            *is_f64_out = (hdr >= 16) ? 1 : 0;
            *data_out = w + 1;
            return;
        }
    } else if (k == S1_KIND_PAIR) {
        *dim_out = 2; *is_f64_out = 1; *data_out = (const int64_t *)(uintptr_t)a_ptr;
    }
}

int64_t s1_alg_from_vec(int64_t is_f64, int64_t dim, int64_t r, int64_t im_arr) {
    int64_t out = s1_box_alloc_zeroed(dim + 1, 0);
    int64_t *wo = (int64_t *)(uintptr_t)out;
    wo[0] = (is_f64 ? 16 : 0) | dim;
    wo[1] = r;
    if (!is_f64) s1_int_dup(r);
    const S1Arr *a = im_arr != 0 ? (const S1Arr *)(uintptr_t)im_arr : g_empty_arr_ptr;
    for (int64_t i = 1; i < dim; ++i) {
        int64_t v = (i - 1 < a->len) ? s1_arr_at(a, i - 1) : 0;
        wo[i + 1] = v;
        if (!is_f64) s1_int_dup(v);
    }
    return out;
}

int64_t s1_alg_re_i64(int64_t a_ptr) {
    int d = 0, isf = 0; const int64_t *w = NULL;
    s1_alg_info(a_ptr, &d, &isf, &w);
    if (d <= 0) return 0;
    int64_t v = w[0];
    if (!isf) s1_int_dup(v);
    return v;
}

double s1_alg_re_f64(int64_t a_ptr) {
    int d = 0, isf = 0; const int64_t *w = NULL;
    s1_alg_info(a_ptr, &d, &isf, &w);
    return d > 0 ? s1_f64_from_bits(w[0]) : 0.0;
}

int64_t s1_alg_im_ci(int64_t a_ptr) {
    int d = 0, isf = 0; const int64_t *w = NULL;
    s1_alg_info(a_ptr, &d, &isf, &w);
    if (d < 2) return 0;
    int64_t v = w[1];
    if (!isf) s1_int_dup(v);
    return v;
}

double s1_alg_im_cf(int64_t a_ptr) {
    int d = 0, isf = 0; const int64_t *w = NULL;
    s1_alg_info(a_ptr, &d, &isf, &w);
    return d >= 2 ? s1_f64_from_bits(w[1]) : 0.0;
}

int64_t s1_alg_im_vec(int64_t a_ptr) {
    int d = 0, isf = 0; const int64_t *w = NULL;
    s1_alg_info(a_ptr, &d, &isf, &w);
    int64_t out = s1_arr_empty();
    for (int i = 1; i < d; ++i) {
        int64_t v = w[i];
        if (!isf) s1_int_dup(v);
        out = s1_arr_push_rc(out, v, 0);
    }
    return out;
}

double s1_linalg_norm_sq(int64_t a_ptr) {
    int d = 0, isf = 0; const int64_t *w = NULL;
    s1_alg_info(a_ptr, &d, &isf, &w);
    if (d > 0) {
        double acc = 0.0;
        for (int i = 0; i < d; ++i) { double v = s1_f64_from_bits(w[i]); acc += v * v; }
        return acc;
    }
    if (a_ptr != 0 && s1_is_heap_ptr(a_ptr)) {
        const S1RcHdr *h = s1_chdr((const void *)(uintptr_t)a_ptr);
        if (s1_hdr_kind(h) == S1_KIND_ARR) {
            const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
            double acc = 0.0;
            for (int64_t i = 0; i < a->len; ++i) { double v = s1_f64_from_bits(s1_arr_at(a, i)); acc += v * v; }
            return acc;
        }
    }
    return 0.0;
}

int64_t s1_alg_norm_sq_i64(int64_t a_ptr) {
    int d = 0, isf = 0; const int64_t *w = NULL;
    s1_alg_info(a_ptr, &d, &isf, &w);
    if (d > 0) {
        int64_t acc = 0;
        for (int i = 0; i < d; ++i) {
            int64_t sq = s1_int_mul_slow(w[i], w[i]);
            int64_t nxt = s1_int_add_slow(acc, sq);
            s1_int_drop(acc); s1_int_drop(sq);
            acc = nxt;
        }
        return acc;
    }
    if (a_ptr != 0 && s1_is_heap_ptr(a_ptr) && s1_hdr_kind(s1_chdr((const void *)(uintptr_t)a_ptr)) == S1_KIND_ARR) {
        const S1Arr *a = (const S1Arr *)(uintptr_t)a_ptr;
        int64_t acc = 0;
        for (int64_t i = 0; i < a->len; ++i) {
            int64_t v = s1_arr_at(a, i);
            int64_t sq = s1_int_mul_slow(v, v);
            int64_t nxt = s1_int_add_slow(acc, sq);
            s1_int_drop(acc); s1_int_drop(sq);
            acc = nxt;
        }
        return acc;
    }
    return 0;
}

double s1_alg_abs(int64_t a_ptr) {
    int d = 0, isf = 0; const int64_t *w = NULL;
    s1_alg_info(a_ptr, &d, &isf, &w);
    if (d <= 0) return s1_f64_sqrt_impl(s1_linalg_norm_sq(a_ptr));
    double m = 0.0;
    int has_nan = 0;
    for (int i = 0; i < d; ++i) {
        double v = s1_f64_from_bits(w[i]);
        if (s1_f64_isinf(v)) return s1_f64_pos_inf();
        if (s1_f64_isnan(v)) { has_nan = 1; continue; }
        double av = s1_f64_fabs_bits(v);
        if (av > m) m = av;
    }
    if (has_nan) return s1_f64_qnan();
    if (m == 0.0) return 0.0;
    double acc = 0.0;
    for (int i = 0; i < d; ++i) { double r = s1_f64_from_bits(w[i]) / m; acc += r * r; }
    return m * s1_f64_sqrt_impl(acc);
}

int64_t s1_alg_eq(int64_t a_ptr, int64_t b_ptr) {
    if (a_ptr == b_ptr) return 1;
    int da = 0, ia = 0, db = 0, ib = 0; const int64_t *wa = NULL, *wb = NULL;
    s1_alg_info(a_ptr, &da, &ia, &wa);
    s1_alg_info(b_ptr, &db, &ib, &wb);
    if (da <= 0 || da != db || ia != ib) return 0;
    for (int i = 0; i < da; ++i) {
        if (ia) {
            if (s1_f64_from_bits(wa[i]) != s1_f64_from_bits(wb[i])) return 0;
        } else {
            if (!s1_int_cmp_slow(wa[i], wb[i], 4)) return 0;
        }
    }
    return 1;
}

static void s1_cd_mul_i64(int dim, const int64_t *a, const int64_t *b, int64_t *out) {
    if (dim == 1) { out[0] = s1_int_mul_slow(a[0], b[0]); return; }
    int h = dim >> 1;
    int64_t cb[4], csh[4], t1[4], t2[4], t3[4], t4[4];
    cb[0] = b[0]; csh[0] = b[h];
    s1_int_dup(cb[0]); s1_int_dup(csh[0]);
    for (int i = 1; i < h; ++i) { cb[i] = s1_int_neg_slow(b[i]); csh[i] = s1_int_neg_slow(b[h + i]); }
    s1_cd_mul_i64(h, a, b, t1);
    s1_cd_mul_i64(h, csh, a + h, t2);
    s1_cd_mul_i64(h, b + h, a, t3);
    s1_cd_mul_i64(h, a + h, cb, t4);
    for (int i = 0; i < h; ++i) {
        out[i] = s1_int_sub_slow(t1[i], t2[i]);
        out[h + i] = s1_int_add_slow(t3[i], t4[i]);
        s1_int_drop(cb[i]); s1_int_drop(csh[i]);
        s1_int_drop(t1[i]); s1_int_drop(t2[i]); s1_int_drop(t3[i]); s1_int_drop(t4[i]);
    }
}

static void s1_cd_mul_f64(int dim, const double *a, const double *b, double *out) {
    if (dim == 1) { out[0] = a[0] * b[0]; return; }
    int h = dim >> 1;
    double cb[4], csh[4], t1[4], t2[4], t3[4], t4[4];
    cb[0] = b[0]; csh[0] = b[h];
    for (int i = 1; i < h; ++i) { cb[i] = -b[i]; csh[i] = -b[h + i]; }
    s1_cd_mul_f64(h, a, b, t1);
    s1_cd_mul_f64(h, csh, a + h, t2);
    s1_cd_mul_f64(h, b + h, a, t3);
    s1_cd_mul_f64(h, a + h, cb, t4);
    for (int i = 0; i < h; ++i) { out[i] = t1[i] - t2[i]; out[h + i] = t3[i] + t4[i]; }
}

static int64_t s1_alg_alloc_f64(int dim, const double *vals) {
    int64_t out = s1_box_alloc(dim + 1, 0);
    int64_t *wo = (int64_t *)(uintptr_t)out;
    wo[0] = 16 | dim;
    for (int i = 0; i < dim; ++i) wo[i + 1] = s1_f64_to_bits(vals[i]);
    return out;
}

static void s1_alg_inv_f64_vec(int dim, const double *a, double *out) {
    if (dim == 2) {
        double ar = a[0] < 0.0 ? -a[0] : a[0], ai = a[1] < 0.0 ? -a[1] : a[1];
        if (ar >= ai) {
            double r = a[1] / a[0], denom = a[0] + a[1] * r;
            out[0] = 1.0 / denom; out[1] = -r / denom;
        } else {
            double r = a[0] / a[1], denom = a[1] + a[0] * r;
            out[0] = r / denom; out[1] = -1.0 / denom;
        }
        return;
    }
    double m = 0.0;
    for (int i = 0; i < dim; ++i) { double av = a[i] < 0.0 ? -a[i] : a[i]; if (av > m) m = av; }
    if (m == 0.0) { for (int i = 0; i < dim; ++i) out[i] = s1_f64_qnan(); return; }
    double sn = 0.0;
    for (int i = 0; i < dim; ++i) { double s = a[i] / m; sn += s * s; }
    double inv_d = 1.0 / sn;
    out[0] = (a[0] / m) * inv_d / m;
    for (int i = 1; i < dim; ++i) out[i] = -(a[i] / m) * inv_d / m;
}

static double s1_alg_log_abs2(double re, double im) {
    if (s1_f64_isinf(re) || s1_f64_isinf(im)) return s1_f64_pos_inf();
    if (s1_f64_isnan(re) || s1_f64_isnan(im)) return s1_f64_qnan();
    double ar = s1_f64_fabs_bits(re), ai = s1_f64_fabs_bits(im);
    double m = ar > ai ? ar : ai;
    if (m == 0.0) return -s1_f64_pos_inf();
    double sr = re / m, si = im / m;
    return s1_f64_log(m) + 0.5 * s1_f64_log(sr * sr + si * si);
}

int64_t s1_alg_unary(int64_t op, int64_t a_ptr) {
    int d = 0, isf = 0; const int64_t *wa = NULL;
    s1_alg_info(a_ptr, &d, &isf, &wa);
    if (d <= 0) return s1_box_alloc_zeroed(3, 0);
    if (!isf) {
        int64_t out = s1_box_alloc(d + 1, 0);
        int64_t *wo = (int64_t *)(uintptr_t)out;
        wo[0] = d;
        if (op == 0) {
            for (int i = 0; i < d; ++i) wo[i + 1] = s1_int_neg_slow(wa[i]);
        } else {
            wo[1] = wa[0]; s1_int_dup(wo[1]);
            for (int i = 1; i < d; ++i) wo[i + 1] = s1_int_neg_slow(wa[i]);
        }
        return out;
    }
    double a[8], r[8];
    for (int i = 0; i < d; ++i) a[i] = s1_f64_from_bits(wa[i]);
    if (op == 0) {
        for (int i = 0; i < d; ++i) r[i] = -a[i];
    } else if (op == 1) {
        r[0] = a[0]; for (int i = 1; i < d; ++i) r[i] = -a[i];
    } else if (op == 2) { /* cexp (C99 Annex G zero-imag safe) */
        double ea = s1_f64_exp(a[0]);
        if (a[1] == 0.0) {
            r[0] = ea;
            r[1] = a[1];
        } else {
            r[0] = ea * s1_f64_cos(a[1]);
            r[1] = ea * s1_f64_sin(a[1]);
        }
    } else if (op == 3) { /* inv */
        s1_alg_inv_f64_vec(d, a, r);
    } else if (op == 4) { /* csqrt (overflow-free, C99 Annex G signed-zero & inf) */
        double inf = s1_f64_pos_inf();
        if (s1_f64_isinf(a[1])) {
            r[0] = inf;
            r[1] = a[1];
        } else if (s1_f64_isinf(a[0])) {
            if (a[0] > 0.0) {
                r[0] = inf;
                r[1] = s1_f64_isnan(a[1]) ? s1_f64_qnan() : (s1_f64_signbit(a[1]) ? -0.0 : 0.0);
            } else {
                r[0] = s1_f64_isnan(a[1]) ? s1_f64_qnan() : 0.0;
                r[1] = s1_f64_signbit(a[1]) ? -inf : inf;
            }
        } else if (s1_f64_isnan(a[0]) || s1_f64_isnan(a[1])) {
            r[0] = s1_f64_qnan();
            r[1] = s1_f64_qnan();
        } else {
            double ar = s1_f64_fabs_bits(a[0]), ai = s1_f64_fabs_bits(a[1]);
            double m = ar > ai ? ar : ai;
            if (m == 0.0) {
                r[0] = 0.0;
                r[1] = a[1];
            } else {
                double xr = a[0] / m, xi = a[1] / m;
                double sr = s1_f64_sqrt_impl(xr * xr + xi * xi);
                double us = s1_f64_sqrt_impl(0.5 * (sr + s1_f64_fabs_bits(xr)));
                double sm = s1_f64_sqrt_impl(m);
                double u = sm * us;
                double v = sm * (s1_f64_fabs_bits(xi) / (2.0 * us));
                if (a[0] >= 0.0) {
                    r[0] = u;
                    r[1] = s1_f64_signbit(a[1]) ? -v : v;
                } else {
                    r[0] = v;
                    r[1] = s1_f64_signbit(a[1]) ? -u : u;
                }
            }
        }
    } else { /* clog (overflow-free) */
        r[0] = s1_alg_log_abs2(a[0], a[1]);
        r[1] = s1_f64_atan2(a[1], a[0]);
    }
    return s1_alg_alloc_f64(d, r);
}

int64_t s1_alg_binary(int64_t op, int64_t a_ptr, int64_t b_ptr) {
    int d = 0, isf = 0; const int64_t *wa = NULL;
    s1_alg_info(a_ptr, &d, &isf, &wa);
    if (d <= 0) return s1_box_alloc_zeroed(3, 0);
    if (!isf) {
        int64_t out = s1_box_alloc(d + 1, 0);
        int64_t *wo = (int64_t *)(uintptr_t)out;
        wo[0] = d;
        if (op == 0 || op == 1) {
            int db = 0, ib = 0; const int64_t *wb = NULL;
            s1_alg_info(b_ptr, &db, &ib, &wb);
            for (int i = 0; i < d; ++i) {
                int64_t bv = (db == d && wb) ? wb[i] : 0;
                wo[i + 1] = op == 0 ? s1_int_add_slow(wa[i], bv) : s1_int_sub_slow(wa[i], bv);
            }
        } else if (op == 2) {
            for (int i = 0; i < d; ++i) wo[i + 1] = s1_int_mul_slow(wa[i], b_ptr);
        } else if (op == 5) {
            int db = 0, ib = 0; const int64_t *wb = NULL;
            s1_alg_info(b_ptr, &db, &ib, &wb);
            if (db == d && wb) s1_cd_mul_i64(d, wa, wb, wo + 1);
            else for (int i = 0; i < d; ++i) wo[i + 1] = 0;
        } else { /* op == 3: alg_pow */
            int64_t acc[8], base[8], tmp[8];
            acc[0] = 1; for (int i = 1; i < d; ++i) acc[i] = 0;
            for (int i = 0; i < d; ++i) { base[i] = wa[i]; s1_int_dup(base[i]); }
            int64_t n = b_ptr < 0 ? 0 : b_ptr;
            while (n > 0) {
                if (n & 1) {
                    s1_cd_mul_i64(d, acc, base, tmp);
                    for (int i = 0; i < d; ++i) { s1_int_drop(acc[i]); acc[i] = tmp[i]; }
                }
                n >>= 1;
                if (n > 0) {
                    s1_cd_mul_i64(d, base, base, tmp);
                    for (int i = 0; i < d; ++i) { s1_int_drop(base[i]); base[i] = tmp[i]; }
                }
            }
            for (int i = 0; i < d; ++i) { s1_int_drop(base[i]); wo[i + 1] = acc[i]; }
        }
        return out;
    }
    double a[8], b[8], r[8];
    for (int i = 0; i < d; ++i) a[i] = s1_f64_from_bits(wa[i]);
    if (op == 2) {
        double s = s1_f64_from_bits(b_ptr);
        for (int i = 0; i < d; ++i) r[i] = a[i] * s;
        return s1_alg_alloc_f64(d, r);
    }
    if (op == 3) {
        double acc[8], base[8], tmp[8];
        acc[0] = 1.0; for (int i = 1; i < d; ++i) acc[i] = 0.0;
        for (int i = 0; i < d; ++i) base[i] = a[i];
        int64_t n = b_ptr;
        if (n < 0) { s1_alg_inv_f64_vec(d, base, tmp); for (int i = 0; i < d; ++i) base[i] = tmp[i]; n = -n; }
        while (n > 0) {
            if (n & 1) { s1_cd_mul_f64(d, acc, base, tmp); for (int i = 0; i < d; ++i) acc[i] = tmp[i]; }
            n >>= 1;
            if (n > 0) { s1_cd_mul_f64(d, base, base, tmp); for (int i = 0; i < d; ++i) base[i] = tmp[i]; }
        }
        return s1_alg_alloc_f64(d, acc);
    }
    int db = 0, ib = 0; const int64_t *wb = NULL;
    s1_alg_info(b_ptr, &db, &ib, &wb);
    for (int i = 0; i < d; ++i) b[i] = (db == d && wb) ? s1_f64_from_bits(wb[i]) : 0.0;
    if (op == 0) { for (int i = 0; i < d; ++i) r[i] = a[i] + b[i]; }
    else if (op == 1) { for (int i = 0; i < d; ++i) r[i] = a[i] - b[i]; }
    else if (op == 5) { s1_cd_mul_f64(d, a, b, r); }
    else if (op == 6) { /* alg_div: Smith/max-scaled a * inv(b) */
        double ma = 0.0, mb = 0.0;
        for (int i = 0; i < d; ++i) {
            double aa = a[i] < 0.0 ? -a[i] : a[i], bb = b[i] < 0.0 ? -b[i] : b[i];
            if (aa > ma) ma = aa;
            if (bb > mb) mb = bb;
        }
        if (mb == 0.0) { for (int i = 0; i < d; ++i) r[i] = s1_f64_qnan(); }
        else {
            double sa[8], sb[8], isb[8];
            for (int i = 0; i < d; ++i) { sa[i] = ma > 0.0 ? a[i] / ma : 0.0; sb[i] = b[i] / mb; }
            s1_alg_inv_f64_vec(d, sb, isb);
            s1_cd_mul_f64(d, sa, isb, r);
            double sc = ma / mb;
            for (int i = 0; i < d; ++i) r[i] *= sc;
        }
    } else { /* op == 4: cpow = cexp(b * clog(a)) */
        if (b[0] == 0.0 && b[1] == 0.0) {
            r[0] = 1.0; r[1] = 0.0;
        } else if (a[0] == 0.0 && a[1] == 0.0) {
            if (b[0] > 0.0) { r[0] = 0.0; r[1] = 0.0; }
            else if (b[0] < 0.0 && b[1] == 0.0) { r[0] = s1_f64_pos_inf(); r[1] = 0.0; }
            else { r[0] = s1_f64_qnan(); r[1] = s1_f64_qnan(); }
        } else {
            double lre = s1_alg_log_abs2(a[0], a[1]);
            double lim = s1_f64_atan2(a[1], a[0]);
            double pre = (b[1] == 0.0) ? (b[0] * lre) : (b[0] * lre - b[1] * lim);
            double pim = (b[1] == 0.0) ? (b[0] * lim) : (b[0] * lim + b[1] * lre);
            double ea = s1_f64_exp(pre);
            if (pim == 0.0) {
                r[0] = ea; r[1] = 0.0;
            } else {
                r[0] = ea * s1_f64_cos(pim);
                r[1] = ea * s1_f64_sin(pim);
            }
        }
    }
    return s1_alg_alloc_f64(d, r);
}

static double s1_ad_step(double x) {
    double ax = x < 0.0 ? -x : x;
    double scale = 1.0;
    while (scale < ax && scale < 1.0e100) scale *= 2.0;
    return 0.00390625 * scale;
}

static double s1_ad_call_f64(int64_t fn_ptr, double x) {
    if (!s1_is_heap_ptr(fn_ptr)) return 0.0;
    int64_t rb = s1_dyn_call1(fn_ptr, s1_f64_to_bits(x));
    return s1_f64_from_bits(rb);
}

static double s1_ad_call2_f64(int64_t fn_ptr, double x, double y) {
    if (!s1_is_heap_ptr(fn_ptr)) return 0.0;
    int64_t rb = s1_dyn_call2(fn_ptr, s1_f64_to_bits(x), s1_f64_to_bits(y));
    return s1_f64_from_bits(rb);
}

static double s1_ad_deriv_f64(int64_t fn_ptr, double x) {
    double h = s1_ad_step(x);
    double fm3 = s1_ad_call_f64(fn_ptr, x - 3.0 * h);
    double fm2 = s1_ad_call_f64(fn_ptr, x - 2.0 * h);
    double fm1 = s1_ad_call_f64(fn_ptr, x - h);
    double fp1 = s1_ad_call_f64(fn_ptr, x + h);
    double fp2 = s1_ad_call_f64(fn_ptr, x + 2.0 * h);
    double fp3 = s1_ad_call_f64(fn_ptr, x + 3.0 * h);
    return (-fm3 + 9.0 * fm2 - 45.0 * fm1 + 45.0 * fp1 - 9.0 * fp2 + fp3) / (60.0 * h);
}

static double s1_ad_deriv2_x(int64_t fn_ptr, double x, double y) {
    double h = s1_ad_step(x);
    double fm3 = s1_ad_call2_f64(fn_ptr, x - 3.0 * h, y);
    double fm2 = s1_ad_call2_f64(fn_ptr, x - 2.0 * h, y);
    double fm1 = s1_ad_call2_f64(fn_ptr, x - h, y);
    double fp1 = s1_ad_call2_f64(fn_ptr, x + h, y);
    double fp2 = s1_ad_call2_f64(fn_ptr, x + 2.0 * h, y);
    double fp3 = s1_ad_call2_f64(fn_ptr, x + 3.0 * h, y);
    return (-fm3 + 9.0 * fm2 - 45.0 * fm1 + 45.0 * fp1 - 9.0 * fp2 + fp3) / (60.0 * h);
}

static double s1_ad_deriv2_y(int64_t fn_ptr, double x, double y) {
    double h = s1_ad_step(y);
    double fm3 = s1_ad_call2_f64(fn_ptr, x, y - 3.0 * h);
    double fm2 = s1_ad_call2_f64(fn_ptr, x, y - 2.0 * h);
    double fm1 = s1_ad_call2_f64(fn_ptr, x, y - h);
    double fp1 = s1_ad_call2_f64(fn_ptr, x, y + h);
    double fp2 = s1_ad_call2_f64(fn_ptr, x, y + 2.0 * h);
    double fp3 = s1_ad_call2_f64(fn_ptr, x, y + 3.0 * h);
    return (-fm3 + 9.0 * fm2 - 45.0 * fm1 + 45.0 * fp1 - 9.0 * fp2 + fp3) / (60.0 * h);
}

int64_t s1_ad_eval2_rc(int64_t fn_ptr, int64_t a0, int64_t a1, int64_t a0_rc, int64_t a1_rc) {
    if (!s1_is_live_heap_obj(fn_ptr)) return 0;
    s1_dup_elem(a0, a0_rc != 0 ? 1u : 0u);
    s1_dup_elem(a1, a1_rc != 0 ? 1u : 0u);
    return s1_dyn_call2(fn_ptr, a0, a1);
}

int64_t s1_ad_eval2(int64_t fn_ptr, int64_t a0, int64_t a1) {
    if (!s1_is_live_heap_obj(fn_ptr)) return 0;
    if (s1_is_live_heap_obj(a0)) s1_rc_dup(a0); else s1_int_dup(a0);
    if (s1_is_live_heap_obj(a1)) s1_rc_dup(a1); else s1_int_dup(a1);
    return s1_dyn_call2(fn_ptr, a0, a1);
}

typedef int64_t (*S1Clo4)(int64_t env, int64_t a0, int64_t a1, int64_t a2, int64_t a3);
typedef int64_t (*S1Clo5)(int64_t env, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4);

static double s1_ad_call_n(int64_t fn_ptr, int64_t k, const double *xs) {
    if (!s1_is_heap_ptr(fn_ptr) || k <= 0) return 0.0;
    int64_t rb = 0;
    if (k == 1) {
        rb = s1_dyn_call1(fn_ptr, s1_f64_to_bits(xs[0]));
    } else if (k == 2) {
        rb = s1_dyn_call2(fn_ptr, s1_f64_to_bits(xs[0]), s1_f64_to_bits(xs[1]));
    } else if (k == 3) {
        rb = s1_dyn_call3(fn_ptr, s1_f64_to_bits(xs[0]), s1_f64_to_bits(xs[1]), s1_f64_to_bits(xs[2]));
    } else if (k == 4 || k == 5) {
        const int64_t *clo = (const int64_t *)(uintptr_t)fn_ptr;
        int64_t env = clo[1];
        if (s1_clo_env_is_rc(fn_ptr)) s1_rc_dup(env);
        if (k == 4) {
            rb = ((S1Clo4)(uintptr_t)clo[0])(
                env, s1_f64_to_bits(xs[0]), s1_f64_to_bits(xs[1]), s1_f64_to_bits(xs[2]), s1_f64_to_bits(xs[3])
            );
        } else {
            rb = ((S1Clo5)(uintptr_t)clo[0])(
                env, s1_f64_to_bits(xs[0]), s1_f64_to_bits(xs[1]), s1_f64_to_bits(xs[2]),
                s1_f64_to_bits(xs[3]), s1_f64_to_bits(xs[4])
            );
        }
    } else {
        s1_rt_fatal("s1_ad_call_n", "autodiff closure arity > 5 is not supported");
    }
    return s1_f64_from_bits(rb);
}

static double s1_ad_partial_n(int64_t fn_ptr, int64_t k, double *xs, int64_t idx) {
    double x0 = xs[idx];
    double ax = x0 < 0.0 ? -x0 : x0;
    double h = 2.0e-3 * (ax > 1.0 ? ax : 1.0);
    xs[idx] = x0 - 3.0 * h; double fm3 = s1_ad_call_n(fn_ptr, k, xs);
    xs[idx] = x0 - 2.0 * h; double fm2 = s1_ad_call_n(fn_ptr, k, xs);
    xs[idx] = x0 - h;       double fm1 = s1_ad_call_n(fn_ptr, k, xs);
    xs[idx] = x0 + h;       double fp1 = s1_ad_call_n(fn_ptr, k, xs);
    xs[idx] = x0 + 2.0 * h; double fp2 = s1_ad_call_n(fn_ptr, k, xs);
    xs[idx] = x0 + 3.0 * h; double fp3 = s1_ad_call_n(fn_ptr, k, xs);
    xs[idx] = x0;
    return (-fm3 + 9.0 * fm2 - 45.0 * fm1 + 45.0 * fp1 - 9.0 * fp2 + fp3) / (60.0 * h);
}

int64_t s1_ad_grad_n(int64_t fn_ptr, int64_t xs_box, int64_t k) {
    if (k <= 0) return s1_box_alloc_zeroed(0, 0);
    double stk[8];
    if ((uint64_t)k > SIZE_MAX / sizeof(double)) s1_oom_abort("s1_ad_grad_n");
    double *xs = k <= 8 ? stk : (double *)malloc((size_t)k * sizeof(double));
    if (xs == NULL) s1_oom_abort("s1_ad_grad_n");
    const int64_t *xb = (const int64_t *)(uintptr_t)xs_box;
    for (int64_t i = 0; i < k; ++i) xs[i] = s1_f64_from_bits(xb[i]);
    int64_t tup = s1_box_alloc(k, 0);
    int64_t *ws = (int64_t *)(uintptr_t)tup;
    for (int64_t i = 0; i < k; ++i) ws[i] = s1_f64_to_bits(s1_ad_partial_n(fn_ptr, k, xs, i));
    if (xs != stk) free(xs);
    return tup;
}

int64_t s1_ad_jvp_n(int64_t fn_ptr, int64_t xs_box, int64_t vs_box, int64_t k) {
    if (k <= 0) return s1_box_alloc_zeroed(2, 0);
    double stk[8];
    if ((uint64_t)k > SIZE_MAX / sizeof(double)) s1_oom_abort("s1_ad_jvp_n");
    double *xs = k <= 8 ? stk : (double *)malloc((size_t)k * sizeof(double));
    if (xs == NULL) s1_oom_abort("s1_ad_jvp_n");
    const int64_t *xb = (const int64_t *)(uintptr_t)xs_box;
    const int64_t *vb = (const int64_t *)(uintptr_t)vs_box;
    for (int64_t i = 0; i < k; ++i) xs[i] = s1_f64_from_bits(xb[i]);
    double y = s1_ad_call_n(fn_ptr, k, xs);
    double dy = 0.0;
    for (int64_t i = 0; i < k; ++i) dy += s1_ad_partial_n(fn_ptr, k, xs, i) * s1_f64_from_bits(vb[i]);
    if (xs != stk) free(xs);
    int64_t tup = s1_box_alloc(2, 0);
    int64_t *ws = (int64_t *)(uintptr_t)tup;
    ws[0] = s1_f64_to_bits(y);
    ws[1] = s1_f64_to_bits(dy);
    return tup;
}

int64_t s1_ad_vjp_n(int64_t fn_ptr, int64_t xs_box, int64_t dy_bits, int64_t k) {
    if (k <= 0) {
        int64_t cot = s1_box_alloc_zeroed(0, 0);
        int64_t out = s1_box_alloc(2, 2);
        int64_t *ow = (int64_t *)(uintptr_t)out;
        ow[0] = 0; ow[1] = cot;
        return out;
    }
    double stk[8];
    if ((uint64_t)k > SIZE_MAX / sizeof(double)) s1_oom_abort("s1_ad_vjp_n");
    double *xs = k <= 8 ? stk : (double *)malloc((size_t)k * sizeof(double));
    if (xs == NULL) s1_oom_abort("s1_ad_vjp_n");
    const int64_t *xb = (const int64_t *)(uintptr_t)xs_box;
    for (int64_t i = 0; i < k; ++i) xs[i] = s1_f64_from_bits(xb[i]);
    double y = s1_ad_call_n(fn_ptr, k, xs);
    double dy = s1_f64_from_bits(dy_bits);
    int64_t cot = s1_box_alloc(k, 0);
    int64_t *cw = (int64_t *)(uintptr_t)cot;
    for (int64_t i = 0; i < k; ++i) cw[i] = s1_f64_to_bits(s1_ad_partial_n(fn_ptr, k, xs, i) * dy);
    if (xs != stk) free(xs);
    int64_t out = s1_box_alloc(2, 2);
    int64_t *ow = (int64_t *)(uintptr_t)out;
    ow[0] = s1_f64_to_bits(y);
    ow[1] = cot;
    return out;
}

static int64_t s1_ad_pullback_tramp(int64_t env_ptr, int64_t dy_bits) {
    double slope = env_ptr != 0 ? s1_f64_from_bits(((const int64_t *)(uintptr_t)env_ptr)[0]) : 0.0;
    s1_rc_drop(env_ptr);
    return s1_f64_to_bits(slope * s1_f64_from_bits(dy_bits));
}

double s1_ad_grad(int64_t fn_ptr, int64_t x_bits) {
    return s1_ad_deriv_f64(fn_ptr, s1_f64_from_bits(x_bits));
}

int64_t s1_ad_jvp(int64_t fn_ptr, int64_t x_bits, int64_t dx_bits) {
    double x = s1_f64_from_bits(x_bits);
    double dx = s1_f64_from_bits(dx_bits);
    double y = s1_ad_call_f64(fn_ptr, x);
    double dy = s1_ad_deriv_f64(fn_ptr, x) * dx;
    int64_t tup = s1_box_alloc(2, 0);
    int64_t *ws = (int64_t *)(uintptr_t)tup;
    ws[0] = s1_f64_to_bits(y);
    ws[1] = s1_f64_to_bits(dy);
    return tup;
}

int64_t s1_ad_vjp3(int64_t fn_ptr, int64_t x_bits, int64_t dy_bits) {
    return s1_ad_jvp(fn_ptr, x_bits, dy_bits);
}

int64_t s1_ad_vjp2(int64_t fn_ptr, int64_t x_bits) {
    double x = s1_f64_from_bits(x_bits);
    double y = s1_ad_call_f64(fn_ptr, x);
    double slope = s1_ad_deriv_f64(fn_ptr, x);
    int64_t env = s1_box_alloc(1, 0);
    ((int64_t *)(uintptr_t)env)[0] = s1_f64_to_bits(slope);
    int64_t clo = s1_box_pair_rc((int64_t)(uintptr_t)&s1_ad_pullback_tramp, env, S1_PAIR_W1_RC);
    int64_t tup = s1_box_alloc(2, 2);
    int64_t *ws = (int64_t *)(uintptr_t)tup;
    ws[0] = s1_f64_to_bits(y);
    ws[1] = clo;
    return tup;
}

double s1_ad_hvp(int64_t fn_ptr, int64_t x_bits, int64_t dx_bits) {
    double x = s1_f64_from_bits(x_bits);
    double dx = s1_f64_from_bits(dx_bits);
    double h = s1_ad_step(x);
    double fm2 = s1_ad_call_f64(fn_ptr, x - 2.0 * h);
    double fm1 = s1_ad_call_f64(fn_ptr, x - h);
    double f0  = s1_ad_call_f64(fn_ptr, x);
    double fp1 = s1_ad_call_f64(fn_ptr, x + h);
    double fp2 = s1_ad_call_f64(fn_ptr, x + 2.0 * h);
    double d2 = (-fm2 + 16.0 * fm1 - 30.0 * f0 + 16.0 * fp1 - fp2) / (12.0 * h * h);
    return d2 * dx;
}

static double s1_ad_call_n_words(int64_t fn_ptr, int nargs, const int64_t *ws, const int *is_rc) {
    if (!s1_is_heap_ptr(fn_ptr)) return 0.0;
    for (int i = 0; i < nargs; ++i) {
        if (is_rc[i]) s1_rc_dup(ws[i]);
    }
    int64_t rb = 0;
    if (nargs == 1) rb = s1_dyn_call1(fn_ptr, ws[0]);
    else if (nargs == 2) rb = s1_dyn_call2(fn_ptr, ws[0], ws[1]);
    else if (nargs == 3) rb = s1_dyn_call3(fn_ptr, ws[0], ws[1], ws[2]);
    return s1_f64_from_bits(rb);
}

static int64_t s1_ad_grad_one_slot(
    int64_t fn_ptr,
    int nargs,
    const int64_t *base_ws,
    const int *m_lens,
    int slot
) {
    int is_rc[3] = { m_lens[0] > 0, m_lens[1] > 0, m_lens[2] > 0 };
    int64_t call_ws[3] = { base_ws[0], base_ws[1], base_ws[2] };
    int nf = m_lens[slot];
    if (nf <= 0) {
        double x = s1_f64_from_bits(base_ws[slot]);
        double h = s1_ad_step(x);
        call_ws[slot] = s1_f64_to_bits(x - 2.0 * h);
        double fm2 = s1_ad_call_n_words(fn_ptr, nargs, call_ws, is_rc);
        call_ws[slot] = s1_f64_to_bits(x - h);
        double fm1 = s1_ad_call_n_words(fn_ptr, nargs, call_ws, is_rc);
        call_ws[slot] = s1_f64_to_bits(x + h);
        double fp1 = s1_ad_call_n_words(fn_ptr, nargs, call_ws, is_rc);
        call_ws[slot] = s1_f64_to_bits(x + 2.0 * h);
        double fp2 = s1_ad_call_n_words(fn_ptr, nargs, call_ws, is_rc);
        return s1_f64_to_bits((fm2 - 8.0 * fm1 + 8.0 * fp1 - fp2) / (12.0 * h));
    }
    int64_t gbox = s1_box_alloc_zeroed(nf, 0);
    int64_t tmp = s1_box_alloc_zeroed(nf, 0);
    const int64_t *src = (const int64_t *)(uintptr_t)base_ws[slot];
    int64_t *gw = (int64_t *)(uintptr_t)gbox;
    int64_t *tw = (int64_t *)(uintptr_t)tmp;
    for (int j = 0; j < nf; ++j) tw[j] = src[j];
    call_ws[slot] = tmp;
    for (int j = 0; j < nf; ++j) {
        double x = s1_f64_from_bits(src[j]);
        double h = s1_ad_step(x);
        tw[j] = s1_f64_to_bits(x - 2.0 * h);
        double fm2 = s1_ad_call_n_words(fn_ptr, nargs, call_ws, is_rc);
        tw[j] = s1_f64_to_bits(x - h);
        double fm1 = s1_ad_call_n_words(fn_ptr, nargs, call_ws, is_rc);
        tw[j] = s1_f64_to_bits(x + h);
        double fp1 = s1_ad_call_n_words(fn_ptr, nargs, call_ws, is_rc);
        tw[j] = s1_f64_to_bits(x + 2.0 * h);
        double fp2 = s1_ad_call_n_words(fn_ptr, nargs, call_ws, is_rc);
        tw[j] = src[j];
        gw[j] = s1_f64_to_bits((fm2 - 8.0 * fm1 + 8.0 * fp1 - fp2) / (12.0 * h));
    }
    s1_rc_drop(tmp);
    return gbox;
}

int64_t s1_ad_grad1_rec(int64_t fn_ptr, int64_t w0, int64_t nfields) {
    int64_t base_ws[3] = { w0, 0, 0 };
    int m_lens[3] = { (int)nfields, 0, 0 };
    return s1_ad_grad_one_slot(fn_ptr, 1, base_ws, m_lens, 0);
}

int64_t s1_ad_grad2(int64_t fn_ptr, int64_t x_bits, int64_t y_bits) {
    double x = s1_f64_from_bits(x_bits);
    double y = s1_f64_from_bits(y_bits);
    double gx = s1_ad_deriv2_x(fn_ptr, x, y);
    double gy = s1_ad_deriv2_y(fn_ptr, x, y);
    int64_t tup = s1_box_alloc(2, 0);
    int64_t *ws = (int64_t *)(uintptr_t)tup;
    ws[0] = s1_f64_to_bits(gx);
    ws[1] = s1_f64_to_bits(gy);
    return tup;
}

int64_t s1_ad_grad2_gen(int64_t fn_ptr, int64_t w0, int64_t w1, int64_t packed_m) {
    int64_t base_ws[3] = { w0, w1, 0 };
    int m_lens[3] = { (int)(packed_m & 0xFFFF), (int)((packed_m >> 16) & 0xFFFF), 0 };
    int64_t rc_mask = (m_lens[0] > 0 ? 1 : 0) | (m_lens[1] > 0 ? 2 : 0);
    int64_t tup = s1_box_alloc(2, rc_mask);
    int64_t *ws = (int64_t *)(uintptr_t)tup;
    ws[0] = s1_ad_grad_one_slot(fn_ptr, 2, base_ws, m_lens, 0);
    ws[1] = s1_ad_grad_one_slot(fn_ptr, 2, base_ws, m_lens, 1);
    return tup;
}

int64_t s1_ad_grad3(int64_t fn_ptr, int64_t w0, int64_t w1, int64_t w2, int64_t packed_m) {
    int64_t base_ws[3] = { w0, w1, w2 };
    int m_lens[3] = {
        (int)(packed_m & 0xFFFF),
        (int)((packed_m >> 16) & 0xFFFF),
        (int)((packed_m >> 32) & 0xFFFF)
    };
    int64_t rc_mask = (m_lens[0] > 0 ? 1 : 0) | (m_lens[1] > 0 ? 2 : 0) | (m_lens[2] > 0 ? 4 : 0);
    int64_t tup = s1_box_alloc(3, rc_mask);
    int64_t *ws = (int64_t *)(uintptr_t)tup;
    ws[0] = s1_ad_grad_one_slot(fn_ptr, 3, base_ws, m_lens, 0);
    ws[1] = s1_ad_grad_one_slot(fn_ptr, 3, base_ws, m_lens, 1);
    ws[2] = s1_ad_grad_one_slot(fn_ptr, 3, base_ws, m_lens, 2);
    return tup;
}

int64_t s1_ad_jvp2(int64_t fn_ptr, int64_t x_bits, int64_t y_bits, int64_t dx_bits, int64_t dy_bits) {
    double x = s1_f64_from_bits(x_bits);
    double y = s1_f64_from_bits(y_bits);
    double dx = s1_f64_from_bits(dx_bits);
    double dy = s1_f64_from_bits(dy_bits);
    double val = s1_ad_call2_f64(fn_ptr, x, y);
    double gx = s1_ad_deriv2_x(fn_ptr, x, y);
    double gy = s1_ad_deriv2_y(fn_ptr, x, y);
    int64_t tup = s1_box_alloc(2, 0);
    int64_t *ws = (int64_t *)(uintptr_t)tup;
    ws[0] = s1_f64_to_bits(val);
    ws[1] = s1_f64_to_bits(gx * dx + gy * dy);
    return tup;
}

static int64_t s1_ad_jvp_curry1_tramp(int64_t fn_ptr, int64_t x_bits, int64_t dx_bits) {
    int64_t res = s1_ad_jvp(fn_ptr, x_bits, dx_bits);
    s1_rc_drop(fn_ptr);
    return res;
}

static int64_t s1_ad_jvp_curry2_tramp(
    int64_t fn_ptr,
    int64_t x_bits,
    int64_t y_bits,
    int64_t dx_bits,
    int64_t dy_bits
) {
    int64_t res = s1_ad_jvp2(fn_ptr, x_bits, y_bits, dx_bits, dy_bits);
    s1_rc_drop(fn_ptr);
    return res;
}

static int64_t s1_ad_grad_curry1_tramp(int64_t fn_ptr, int64_t x_bits) {
    double g = s1_ad_grad(fn_ptr, x_bits);
    s1_rc_drop(fn_ptr);
    return s1_f64_to_bits(g);
}

static int64_t s1_ad_grad2_curry1_tramp(int64_t fn_ptr, int64_t x_bits) {
    double g2 = s1_ad_hvp(fn_ptr, x_bits, s1_f64_to_bits(1.0));
    s1_rc_drop(fn_ptr);
    return s1_f64_to_bits(g2);
}

static int64_t s1_ad_grad_curry2_tramp(int64_t fn_ptr, int64_t x_bits, int64_t y_bits) {
    int64_t res = s1_ad_grad2(fn_ptr, x_bits, y_bits);
    s1_rc_drop(fn_ptr);
    return res;
}

int64_t s1_ad_grad_curry1(int64_t fn_ptr) {
    if (s1_is_heap_ptr(fn_ptr)) {
        const int64_t *clo = (const int64_t *)(uintptr_t)fn_ptr;
        if (clo[0] == (int64_t)(uintptr_t)&s1_ad_grad_curry1_tramp && clo[1] != 0) {
            int64_t inner = clo[1];
            s1_rc_dup(inner);
            return s1_box_pair_rc((int64_t)(uintptr_t)&s1_ad_grad2_curry1_tramp, inner, S1_PAIR_W1_RC);
        }
        s1_rc_dup(fn_ptr);
    }
    return s1_box_pair_rc((int64_t)(uintptr_t)&s1_ad_grad_curry1_tramp, fn_ptr, S1_PAIR_W1_RC);
}

int64_t s1_ad_grad_curry2(int64_t fn_ptr) {
    if (s1_is_heap_ptr(fn_ptr)) s1_rc_dup(fn_ptr);
    return s1_box_pair_rc((int64_t)(uintptr_t)&s1_ad_grad_curry2_tramp, fn_ptr, S1_PAIR_W1_RC);
}

double s1_ad_integral_f64(int64_t fn_ptr, int64_t b_bits, int64_t c0_bits) {
    static const double GL5_X[5] = {
        -0.90617984593866399280, -0.53846931010568309104, 0.0,
         0.53846931010568309104,  0.90617984593866399280
    };
    static const double GL5_W[5] = {
        0.23692688505618908751, 0.47862867049936646804, 0.56888888888888888889,
        0.47862867049936646804, 0.23692688505618908751
    };
    double b = s1_f64_from_bits(b_bits);
    double c0 = s1_f64_from_bits(c0_bits);
    if (b == 0.0) return c0;
    double half = 0.5 * b;
    double acc = 0.0;
    for (int i = 0; i < 5; ++i) {
        double t = half * (1.0 + GL5_X[i]);
        acc += GL5_W[i] * s1_ad_call_f64(fn_ptr, t);
    }
    return c0 + half * acc;
}

int64_t s1_ad_integral_int(int64_t fn_ptr, int64_t b, int64_t c0) {
    if (b == 0) return c0;
    /* Exact Newton finite-difference cubic polynomial integration over t in [0, b]:
     * f(t) = f0 + d1*t + d2*t*(t-1)/2 + d3*t*(t-1)*(t-2)/6
     * => int_0^b f(t) dt = f0*b + d1*b^2/2 + d2*(2*b^3 - 3*b^2)/12 + d3*(b^4 - 4*b^3 + 4*b^2)/24 */
    int64_t f0 = s1_dyn_call1(fn_ptr, 0);
    int64_t f1 = s1_dyn_call1(fn_ptr, 1);
    int64_t f2 = s1_dyn_call1(fn_ptr, 2);
    int64_t f3 = s1_dyn_call1(fn_ptr, 3);
    int64_t d1 = f1 - f0;
    int64_t d2 = f2 - 2 * f1 + f0;
    int64_t d3 = f3 - 3 * f2 + 3 * f1 - f0;
    int64_t b2 = b * b;
    int64_t b3 = b2 * b;
    int64_t b4 = b3 * b;
    int64_t num = 24 * f0 * b + 12 * d1 * b2 + 2 * d2 * (2 * b3 - 3 * b2) + d3 * (b4 - 4 * b3 + 4 * b2);
    return s1_bi_sanitize_i64(c0 + num / 24);
}

static int64_t s1_ad_integral_f64_tramp(int64_t fn_ptr, int64_t b_bits, int64_t c0_bits) {
    double r = s1_ad_integral_f64(fn_ptr, b_bits, c0_bits);
    s1_rc_drop(fn_ptr);
    return s1_f64_to_bits(r);
}

static int64_t s1_ad_integral_int_tramp(int64_t fn_ptr, int64_t b, int64_t c0) {
    int64_t r = s1_ad_integral_int(fn_ptr, b, c0);
    s1_rc_drop(fn_ptr);
    return r;
}

int64_t s1_ad_integral_curry(int64_t fn_ptr, int64_t is_int) {
    if (s1_is_heap_ptr(fn_ptr)) s1_rc_dup(fn_ptr);
    int64_t tramp = is_int != 0
        ? (int64_t)(uintptr_t)&s1_ad_integral_int_tramp
        : (int64_t)(uintptr_t)&s1_ad_integral_f64_tramp;
    return s1_box_pair_rc(tramp, fn_ptr, S1_PAIR_W1_RC);
}

int64_t s1_ad_jvp_curry1(int64_t fn_ptr) {
    if (s1_is_heap_ptr(fn_ptr)) s1_rc_dup(fn_ptr);
    return s1_box_pair_rc((int64_t)(uintptr_t)&s1_ad_jvp_curry1_tramp, fn_ptr, S1_PAIR_W1_RC);
}

int64_t s1_ad_jvp_curry2(int64_t fn_ptr) {
    if (s1_is_heap_ptr(fn_ptr)) s1_rc_dup(fn_ptr);
    return s1_box_pair_rc((int64_t)(uintptr_t)&s1_ad_jvp_curry2_tramp, fn_ptr, S1_PAIR_W1_RC);
}

static int64_t s1_ad_pullback2_tramp(int64_t env_ptr, int64_t dy_bits) {
    double gx = env_ptr != 0 ? s1_f64_from_bits(((const int64_t *)(uintptr_t)env_ptr)[0]) : 0.0;
    double gy = env_ptr != 0 ? s1_f64_from_bits(((const int64_t *)(uintptr_t)env_ptr)[1]) : 0.0;
    s1_rc_drop(env_ptr);
    double u = s1_f64_from_bits(dy_bits);
    int64_t cot = s1_box_alloc(2, 0);
    int64_t *ws = (int64_t *)(uintptr_t)cot;
    ws[0] = s1_f64_to_bits(gx * u);
    ws[1] = s1_f64_to_bits(gy * u);
    return cot;
}

int64_t s1_ad_vjp2_2(int64_t fn_ptr, int64_t x_bits, int64_t y_bits) {
    double x = s1_f64_from_bits(x_bits);
    double y = s1_f64_from_bits(y_bits);
    double val = s1_ad_call2_f64(fn_ptr, x, y);
    double gx = s1_ad_deriv2_x(fn_ptr, x, y);
    double gy = s1_ad_deriv2_y(fn_ptr, x, y);
    int64_t env = s1_box_alloc(2, 0);
    int64_t *ew = (int64_t *)(uintptr_t)env;
    ew[0] = s1_f64_to_bits(gx);
    ew[1] = s1_f64_to_bits(gy);
    int64_t clo = s1_box_pair_rc((int64_t)(uintptr_t)&s1_ad_pullback2_tramp, env, S1_PAIR_W1_RC);
    int64_t tup = s1_box_alloc(2, 2);
    int64_t *ws = (int64_t *)(uintptr_t)tup;
    ws[0] = s1_f64_to_bits(val);
    ws[1] = clo;
    return tup;
}

int64_t s1_ad_vjp4_2(int64_t fn_ptr, int64_t x_bits, int64_t y_bits, int64_t u_bits) {
    double x = s1_f64_from_bits(x_bits);
    double y = s1_f64_from_bits(y_bits);
    double u = s1_f64_from_bits(u_bits);
    double val = s1_ad_call2_f64(fn_ptr, x, y);
    double gx = s1_ad_deriv2_x(fn_ptr, x, y);
    double gy = s1_ad_deriv2_y(fn_ptr, x, y);
    int64_t cot = s1_box_alloc(2, 0);
    int64_t *cw = (int64_t *)(uintptr_t)cot;
    cw[0] = s1_f64_to_bits(gx * u);
    cw[1] = s1_f64_to_bits(gy * u);
    int64_t tup = s1_box_alloc(2, 2);
    int64_t *ws = (int64_t *)(uintptr_t)tup;
    ws[0] = s1_f64_to_bits(val);
    ws[1] = cot;
    return tup;
}

/* ---- MainArgs synthetic record carrier (used by unit tests calling main({...})) ---- */
int64_t s1_main_args_new(int64_t args_arr, int64_t stdin_arr) {
    int64_t box = s1_box_alloc(2, 3);
    int64_t *ws = (int64_t *)(uintptr_t)box;
    int64_t a = args_arr ? args_arr : s1_arr_empty();
    int64_t s = stdin_arr ? stdin_arr : s1_arr_empty();
    if (args_arr) s1_rc_dup(a);
    if (stdin_arr) s1_rc_dup(s);
    ws[0] = a;
    ws[1] = s;
    return box;
}

int64_t s1_main_args_get(int64_t m) {
    if (m == 0) return s1_argv_get();
    int64_t a = ((const int64_t *)(uintptr_t)m)[0];
    s1_rc_dup(a);
    return a;
}

int64_t s1_main_stdin_get(int64_t m) {
    if (m == 0) return s1_stdin_lines();
    int64_t s = ((const int64_t *)(uintptr_t)m)[1];
    s1_rc_dup(s);
    return s;
}

/* ---- Scoped 1-arg pure int->int self-recursion memoizer (0-leak on depth->0) ---- */
typedef struct {
    int64_t key;
    int64_t val;
    uint64_t hash;
} S1Memo1Ent;

typedef struct {
    int64_t fn_id;
    int64_t depth;
    size_t len;
    size_t cap;
    S1Memo1Ent *ents;
    size_t ht_cap;
    size_t *ht; /* open-addressing table: 0 = empty, else index + 1 into ents */
} S1Memo1Slot;

static S1Memo1Slot *g_s1_memo1 = NULL;
static size_t g_s1_memo1_len = 0;
static size_t g_s1_memo1_cap = 0;
static size_t *g_s1_memo1_ht = NULL;
static size_t g_s1_memo1_ht_cap = 0;
static size_t g_s1_memo1_last_idx = (size_t)-1;

static inline uint64_t s1_memo1_key_hash(int64_t fn_id, int64_t arg) {
    uint64_t kh = s1_scalar_hash(arg);
    return s1_mix_u64(kh ^ ((uint64_t)fn_id * 0x9E3779B97F4A7C15ULL));
}

static void s1_memo1_fn_ht_rehash(size_t ncap) {
    if (ncap == 0u || (ncap & (ncap - 1u)) != 0u || ncap > SIZE_MAX / sizeof(size_t)) {
        s1_oom_abort("s1_memo1_fn_ht_rehash");
    }
    size_t *nht = (size_t *)calloc(ncap, sizeof(size_t));
    if (nht == NULL) s1_oom_abort("s1_memo1_fn_ht_rehash");
    size_t mask = ncap - 1u;
    for (size_t i = 0u; i < g_s1_memo1_len; ++i) {
        size_t pos = (size_t)s1_mix_u64((uint64_t)g_s1_memo1[i].fn_id) & mask;
        while (nht[pos] != 0u) pos = (pos + 1u) & mask;
        nht[pos] = i + 1u;
    }
    free(g_s1_memo1_ht);
    g_s1_memo1_ht = nht;
    g_s1_memo1_ht_cap = ncap;
}

static S1Memo1Slot *s1_memo1_slot(int64_t fn_id) {
    if (g_s1_memo1_last_idx < g_s1_memo1_len && g_s1_memo1[g_s1_memo1_last_idx].fn_id == fn_id) {
        return &g_s1_memo1[g_s1_memo1_last_idx];
    }
    if (g_s1_memo1_ht_cap != 0u) {
        size_t mask = g_s1_memo1_ht_cap - 1u;
        size_t pos = (size_t)s1_mix_u64((uint64_t)fn_id) & mask;
        while (g_s1_memo1_ht[pos] != 0u) {
            size_t idx = g_s1_memo1_ht[pos] - 1u;
            if (g_s1_memo1[idx].fn_id == fn_id) {
                g_s1_memo1_last_idx = idx;
                return &g_s1_memo1[idx];
            }
            pos = (pos + 1u) & mask;
        }
    }
    if (!g_atexit_reg) { g_atexit_reg = 1; atexit(s1_rc_atexit); }
    if (g_s1_memo1_len == g_s1_memo1_cap) {
        size_t ncap = g_s1_memo1_cap ? g_s1_memo1_cap * 2u : 8u;
        if (ncap < g_s1_memo1_cap || ncap > SIZE_MAX / sizeof(S1Memo1Slot)) {
            s1_oom_abort("s1_memo1_slot");
        }
        S1Memo1Slot *ns = (S1Memo1Slot *)realloc(g_s1_memo1, ncap * sizeof(S1Memo1Slot));
        if (ns == NULL) s1_oom_abort("s1_memo1_slot");
        g_s1_memo1 = ns;
        g_s1_memo1_cap = ncap;
    }
    if (g_s1_memo1_ht_cap == 0u) {
        s1_memo1_fn_ht_rehash(16u);
    } else if ((g_s1_memo1_len + 1u) * 2u >= g_s1_memo1_ht_cap) {
        if (g_s1_memo1_ht_cap > SIZE_MAX / 2u) s1_oom_abort("s1_memo1_slot");
        s1_memo1_fn_ht_rehash(g_s1_memo1_ht_cap * 2u);
    }
    size_t idx = g_s1_memo1_len++;
    S1Memo1Slot *sl = &g_s1_memo1[idx];
    sl->fn_id = fn_id;
    sl->depth = 0;
    sl->len = 0;
    sl->cap = 0;
    sl->ents = NULL;
    sl->ht_cap = 0;
    sl->ht = NULL;
    size_t mask = g_s1_memo1_ht_cap - 1u;
    size_t pos = (size_t)s1_mix_u64((uint64_t)fn_id) & mask;
    while (g_s1_memo1_ht[pos] != 0u) pos = (pos + 1u) & mask;
    g_s1_memo1_ht[pos] = idx + 1u;
    g_s1_memo1_last_idx = idx;
    return sl;
}

static void s1_memo1_ht_rehash(S1Memo1Slot *sl, size_t ncap) {
    if (ncap == 0u || (ncap & (ncap - 1u)) != 0u || ncap > SIZE_MAX / sizeof(size_t)) {
        s1_oom_abort("s1_memo1_ht_rehash");
    }
    size_t *nht = (size_t *)calloc(ncap, sizeof(size_t));
    if (nht == NULL) s1_oom_abort("s1_memo1_ht_rehash");
    size_t mask = ncap - 1u;
    for (size_t i = 0u; i < sl->len; ++i) {
        size_t pos = (size_t)sl->ents[i].hash & mask;
        while (nht[pos] != 0u) pos = (pos + 1u) & mask;
        nht[pos] = i + 1u;
    }
    free(sl->ht);
    sl->ht = nht;
    sl->ht_cap = ncap;
}

static void s1_memo1_clear_slot(S1Memo1Slot *sl) {
    for (size_t i = 0; i < sl->len; ++i) {
        s1_int_drop(sl->ents[i].key);
        s1_int_drop(sl->ents[i].val);
    }
    free(sl->ents);
    sl->ents = NULL;
    sl->len = 0;
    sl->cap = 0;
    free(sl->ht);
    sl->ht = NULL;
    sl->ht_cap = 0;
}

static void s1_memo1_atexit_free(void) {
    for (size_t i = 0; i < g_s1_memo1_len; ++i) {
        s1_memo1_clear_slot(&g_s1_memo1[i]);
    }
    free(g_s1_memo1);
    g_s1_memo1 = NULL;
    g_s1_memo1_len = 0;
    g_s1_memo1_cap = 0;
    free(g_s1_memo1_ht);
    g_s1_memo1_ht = NULL;
    g_s1_memo1_ht_cap = 0;
    g_s1_memo1_last_idx = (size_t)-1;
}

int64_t s1_memo1_enter(int64_t fn_id, int64_t arg) {
    S1Memo1Slot *sl = s1_memo1_slot(fn_id);
    sl->depth += 1;
    if (sl->ht_cap == 0u) return 0;
    uint64_t h = s1_memo1_key_hash(fn_id, arg);
    size_t mask = sl->ht_cap - 1u;
    size_t pos = (size_t)h & mask;
    int arg_bi = (g_s1_bigint_active != 0) && s1_is_bi(arg);
    while (sl->ht[pos] != 0u) {
        size_t idx = sl->ht[pos] - 1u;
        if (sl->ents[idx].hash == h) {
            int64_t k = sl->ents[idx].key;
            int eq = (!arg_bi && (g_s1_bigint_active == 0 || !s1_is_bi(k)))
                ? (k == arg)
                : (s1_int_cmp_slow(k, arg, 4) != 0);
            if (eq) return (int64_t)(idx + 1u);
        }
        pos = (pos + 1u) & mask;
    }
    return 0;
}

int64_t s1_memo1_get_exit(int64_t fn_id, int64_t idx1) {
    S1Memo1Slot *sl = s1_memo1_slot(fn_id);
    int64_t val = sl->ents[(size_t)(idx1 - 1)].val;
    s1_int_dup(val);
    sl->depth -= 1;
    if (sl->depth <= 0) {
        sl->depth = 0;
        s1_memo1_clear_slot(sl);
    }
    return val;
}

int64_t s1_memo1_store_exit(int64_t fn_id, int64_t arg, int64_t res) {
    S1Memo1Slot *sl = s1_memo1_slot(fn_id);
    s1_int_dup(res);
    if (sl->depth > 1) {
        if (sl->ht_cap == 0u) {
            s1_memo1_ht_rehash(sl, 128u);
        } else if ((sl->len + 1u) * 2u >= sl->ht_cap) {
            if (sl->ht_cap > SIZE_MAX / 2u) s1_oom_abort("s1_memo1_store_exit");
            s1_memo1_ht_rehash(sl, sl->ht_cap * 2u);
        }
        uint64_t h = s1_memo1_key_hash(fn_id, arg);
        size_t mask = sl->ht_cap - 1u;
        size_t pos = (size_t)h & mask;
        int arg_bi = (g_s1_bigint_active != 0) && s1_is_bi(arg);
        int found = 0;
        while (sl->ht[pos] != 0u) {
            size_t idx = sl->ht[pos] - 1u;
            if (sl->ents[idx].hash == h) {
                int64_t k = sl->ents[idx].key;
                int eq = (!arg_bi && (g_s1_bigint_active == 0 || !s1_is_bi(k)))
                    ? (k == arg)
                    : (s1_int_cmp_slow(k, arg, 4) != 0);
                if (eq) { found = 1; break; }
            }
            pos = (pos + 1u) & mask;
        }
        if (!found) {
            if (sl->len == sl->cap) {
                size_t ncap = sl->cap ? sl->cap * 2u : 64u;
                if (ncap < sl->cap || ncap > SIZE_MAX / sizeof(S1Memo1Ent)) {
                    s1_oom_abort("s1_memo1_store_exit");
                }
                S1Memo1Ent *ne = (S1Memo1Ent *)realloc(sl->ents, ncap * sizeof(S1Memo1Ent));
                if (ne == NULL) s1_oom_abort("s1_memo1_store_exit");
                sl->ents = ne;
                sl->cap = ncap;
            }
            s1_int_dup(arg);
            s1_int_dup(res);
            size_t idx = sl->len++;
            sl->ents[idx].key = arg;
            sl->ents[idx].val = res;
            sl->ents[idx].hash = h;
            sl->ht[pos] = idx + 1u;
        }
    }
    sl->depth -= 1;
    if (sl->depth <= 0) {
        sl->depth = 0;
        s1_memo1_clear_slot(sl);
    }
    return res;
}

static void s1_fma_u64_mul128(uint64_t a, uint64_t b, uint64_t *hi, uint64_t *lo) {
#if defined(__SIZEOF_INT128__)
    s1_u128 p = (s1_u128)a * (s1_u128)b;
    *hi = (uint64_t)(p >> 64);
    *lo = (uint64_t)p;
#else
    uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32;
    uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    *lo = (p00 & 0xFFFFFFFFULL) | (mid << 32);
    *hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
#endif
}

static void s1_fma_unpack(uint64_t bits, int *sign, int *exp, uint64_t *mant) {
    *sign = (int)(bits >> 63);
    int e = (int)((bits >> 52) & 0x7FFULL);
    uint64_t m = bits & 0x000FFFFFFFFFFFFFULL;
    if (e == 0) {
        int lz = __builtin_clzll(m) - 11;
        m <<= lz;
        *exp = -1022 - lz;
    } else {
        m |= (1ULL << 52);
        *exp = e - 1023;
    }
    *mant = m;
}

static void s1_fma_u192_shr_sticky(uint64_t w[3], int sh, int *sticky) {
    if (sh <= 0) return;
    if (sh >= 192) {
        if ((w[0] | w[1] | w[2]) != 0ULL) *sticky = 1;
        w[0] = 0ULL; w[1] = 0ULL; w[2] = 0ULL;
        return;
    }
    while (sh >= 64) {
        if (w[0] != 0ULL) *sticky = 1;
        w[0] = w[1]; w[1] = w[2]; w[2] = 0ULL;
        sh -= 64;
    }
    if (sh > 0) {
        uint64_t mask = (1ULL << sh) - 1ULL;
        if ((w[0] & mask) != 0ULL) *sticky = 1;
        w[0] = (w[0] >> sh) | (w[1] << (64 - sh));
        w[1] = (w[1] >> sh) | (w[2] << (64 - sh));
        w[2] = (w[2] >> sh);
    }
}

static int s1_fma_u192_cmp(const uint64_t a[3], const uint64_t b[3]) {
    if (a[2] != b[2]) return a[2] > b[2] ? 1 : -1;
    if (a[1] != b[1]) return a[1] > b[1] ? 1 : -1;
    if (a[0] != b[0]) return a[0] > b[0] ? 1 : -1;
    return 0;
}

static void s1_fma_u192_add(uint64_t r[3], const uint64_t a[3], const uint64_t b[3]) {
    uint64_t c0 = 0ULL, c1 = 0ULL;
    uint64_t s0 = a[0] + b[0];
    if (s0 < a[0]) c0 = 1ULL;
    uint64_t s1 = a[1] + b[1];
    if (s1 < a[1]) c1 = 1ULL;
    s1 += c0;
    if (s1 < c0) c1 = 1ULL;
    r[0] = s0; r[1] = s1; r[2] = a[2] + b[2] + c1;
}

static void s1_fma_u192_sub(uint64_t r[3], const uint64_t a[3], const uint64_t b[3], int borrow_in) {
    uint64_t br = (uint64_t)borrow_in;
    for (int i = 0; i < 3; ++i) {
        uint64_t ai = a[i], bi = b[i];
        uint64_t d1 = ai - bi;
        uint64_t b1 = (ai < bi) ? 1ULL : 0ULL;
        uint64_t d2 = d1 - br;
        uint64_t b2 = (d1 < br) ? 1ULL : 0ULL;
        r[i] = d2;
        br = b1 | b2;
    }
}

/* Pure C99 zero-libm bit-exact IEEE-754 single-rounded fused multiply-add (round-to-nearest-even). */
static double s1_f64_fma_impl(double a, double b, double c) {
    uint64_t ua = (uint64_t)s1_f64_to_bits(a);
    uint64_t ub = (uint64_t)s1_f64_to_bits(b);
    uint64_t uc = (uint64_t)s1_f64_to_bits(c);
    uint64_t ea_raw = (ua >> 52) & 0x7FFULL;
    uint64_t eb_raw = (ub >> 52) & 0x7FFULL;
    uint64_t ec_raw = (uc >> 52) & 0x7FFULL;
    if (ea_raw == 0x7FFULL || eb_raw == 0x7FFULL || ec_raw == 0x7FFULL) {
        if (a != a || b != b || c != c) return s1_f64_qnan();
        if (ea_raw != 0x7FFULL && eb_raw != 0x7FFULL && ec_raw == 0x7FFULL) return c;
        double r = (a * b) + c;
        return (r != r) ? s1_f64_qnan() : r;
    }
    if ((ua & 0x7FFFFFFFFFFFFFFFULL) == 0ULL || (ub & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) {
        return (a * b) + c;
    }
    if ((uc & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) return a * b;
    int sa, sb, sc, ea, eb, ec;
    uint64_t ma, mb, mc;
    s1_fma_unpack(ua, &sa, &ea, &ma);
    s1_fma_unpack(ub, &sb, &eb, &mb);
    s1_fma_unpack(uc, &sc, &ec, &mc);
    int sp = sa ^ sb;
    uint64_t p_hi, p_lo;
    s1_fma_u64_mul128(ma, mb, &p_hi, &p_lo);
    int ep = ea + eb;
    uint64_t pw[3];
    if (p_hi >= (1ULL << 41)) {
        ep += 1;
        pw[2] = (p_hi << 21) | (p_lo >> 43);
        pw[1] = p_lo << 21;
        pw[0] = 0ULL;
    } else {
        pw[2] = (p_hi << 22) | (p_lo >> 42);
        pw[1] = p_lo << 22;
        pw[0] = 0ULL;
    }
    uint64_t cw[3] = {0ULL, 0ULL, mc << 10};
    int p_ge_c = (ep > ec) || (ep == ec && s1_fma_u192_cmp(pw, cw) >= 0);
    int big_s = p_ge_c ? sp : sc;
    int sml_s = p_ge_c ? sc : sp;
    int big_e = p_ge_c ? ep : ec;
    int diff = p_ge_c ? (ep - ec) : (ec - ep);
    uint64_t big[3], sml[3], rw[3];
    if (p_ge_c) {
        big[0] = pw[0]; big[1] = pw[1]; big[2] = pw[2];
        sml[0] = cw[0]; sml[1] = cw[1]; sml[2] = cw[2];
    } else {
        big[0] = cw[0]; big[1] = cw[1]; big[2] = cw[2];
        sml[0] = pw[0]; sml[1] = pw[1]; sml[2] = pw[2];
    }
    int sticky = 0;
    s1_fma_u192_shr_sticky(sml, diff, &sticky);
    int rsign = big_s;
    int rexp = big_e;
    if (big_s == sml_s) {
        s1_fma_u192_add(rw, big, sml);
        if (rw[2] >= (1ULL << 63)) {
            s1_fma_u192_shr_sticky(rw, 1, &sticky);
            rexp += 1;
        }
    } else {
        if (s1_fma_u192_cmp(big, sml) == 0 && sticky == 0) return 0.0;
        s1_fma_u192_sub(rw, big, sml, sticky);
    }
    while (rw[2] == 0ULL) {
        rw[2] = rw[1]; rw[1] = rw[0]; rw[0] = 0ULL;
        rexp -= 64;
    }
    int lz = __builtin_clzll(rw[2]);
    if (lz == 0) {
        s1_fma_u192_shr_sticky(rw, 1, &sticky);
        rexp += 1;
    } else if (lz > 1) {
        int sh = lz - 1;
        rw[2] = (rw[2] << sh) | (rw[1] >> (64 - sh));
        rw[1] = (rw[1] << sh) | (rw[0] >> (64 - sh));
        rw[0] = (rw[0] << sh);
        rexp -= sh;
    }
    if (rexp < -1022) {
        int sub_sh = -1022 - rexp;
        if (sub_sh > 55) return rsign ? -0.0 : 0.0;
        s1_fma_u192_shr_sticky(rw, sub_sh, &sticky);
        rexp = -1023;
    }
    uint64_t sig = rw[2] >> 10;
    uint64_t guard = (rw[2] >> 9) & 1ULL;
    int st = sticky || ((rw[2] & 0x1FFULL) != 0ULL) || (rw[1] != 0ULL) || (rw[0] != 0ULL);
    if (guard && (st || (sig & 1ULL))) {
        sig += 1ULL;
        if (rexp == -1023) {
            if (sig == (1ULL << 52)) rexp = -1022;
        } else if (sig == (1ULL << 53)) {
            sig >>= 1;
            rexp += 1;
        }
    }
    if (rexp > 1023) {
        return s1_f64_from_bits((int64_t)(((uint64_t)rsign << 63) | 0x7FF0000000000000ULL));
    }
    uint64_t biased = (rexp == -1023) ? 0ULL : (uint64_t)(rexp + 1023);
    uint64_t res_bits = ((uint64_t)rsign << 63) | (biased << 52) | (sig & 0x000FFFFFFFFFFFFFULL);
    return s1_f64_from_bits((int64_t)res_bits);
}

double s1_f64_fma(int64_t a_bits, int64_t b_bits, int64_t c_bits) {
    double r = s1_f64_fma_impl(s1_f64_from_bits(a_bits), s1_f64_from_bits(b_bits), s1_f64_from_bits(c_bits));
    return (r != r) ? s1_f64_qnan() : r;
}

/* --- 10. Exact Arbitrary-Precision Perceus-RC Rationals (`S1_AUX_RAT`) --- */
static uint64_t s1_u64_gcd(uint64_t a, uint64_t b) {
    while (b != 0ULL) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static int64_t s1_rat_alloc_owned(int64_t num, int64_t den) {
    S1Rat *r = (S1Rat *)s1_slab_alloc_cls(
        (uint32_t)(sizeof(S1Rat) / 8u), s1_meta_pack(S1_KIND_STR, S1_AUX_RAT, 0u));
    r->num = num;
    r->den = den;
    return (int64_t)(uintptr_t)r;
}

static int64_t s1_bi_abs_owned(int64_t x) {
    if (s1_int_cmp_slow(x, 0, 12)) return s1_int_neg_slow(x);
    s1_int_dup(x);
    return x;
}

static int64_t s1_bi_gcd_owned(int64_t a, int64_t b) {
    int64_t x = s1_bi_abs_owned(a);
    int64_t y = s1_bi_abs_owned(b);
    while (!s1_int_cmp_slow(y, 0, 4)) {
        int64_t rem = s1_int_mod_slow(x, y);
        s1_int_drop(x);
        x = y;
        y = rem;
    }
    s1_int_drop(y);
    return x;
}

/* Consumes ownership of both `num` and `den` (BigInt-safe) and returns a reduced `S1Rat*` (`den > 0`). */
static int64_t s1_rat_make_owned(int64_t num, int64_t den) {
    if (s1_int_cmp_slow(den, 0, 4)) __builtin_trap();
    if (s1_int_cmp_slow(num, 0, 4)) {
        s1_int_drop(num);
        s1_int_drop(den);
        return s1_rat_alloc_owned(0, 1);
    }
    if (!s1_is_bi(num) && !s1_is_bi(den) && num != INT64_MIN && den != INT64_MIN) {
        if (den < 0) { num = -num; den = -den; }
        uint64_t an = num < 0 ? (uint64_t)(-num) : (uint64_t)num;
        uint64_t g = s1_u64_gcd(an, (uint64_t)den);
        int64_t rn = num < 0 ? -(int64_t)(an / g) : (int64_t)(an / g);
        int64_t rd = (int64_t)((uint64_t)den / g);
        return s1_rat_alloc_owned(s1_bi_sanitize_i64(rn), s1_bi_sanitize_i64(rd));
    }
    if (s1_int_cmp_slow(den, 0, 12)) {
        int64_t nn = s1_int_neg_slow(num);
        int64_t nd = s1_int_neg_slow(den);
        s1_int_drop(num);
        s1_int_drop(den);
        num = nn;
        den = nd;
    }
    int64_t g = s1_bi_gcd_owned(num, den);
    if (!s1_int_cmp_slow(g, 1, 4)) {
        int64_t rn = s1_int_div_slow(num, g);
        int64_t rd = s1_int_div_slow(den, g);
        s1_int_drop(num);
        s1_int_drop(den);
        num = rn;
        den = rd;
    }
    s1_int_drop(g);
    return s1_rat_alloc_owned(num, den);
}

#if defined(__SIZEOF_INT128__)
static int64_t s1_rat_from_i128(int64_t sign_mul, s1_i128 num128, s1_i128 den128) {
    if (sign_mul < 0) num128 = -num128;
    if (den128 < 0) { num128 = -num128; den128 = -den128; }
    if (num128 == 0) return s1_rat_alloc_owned(0, 1);
    s1_u128 an = num128 < 0 ? (s1_u128)(-num128) : (s1_u128)num128;
    s1_u128 ad = (s1_u128)den128;
    s1_u128 ga = an, gb = ad;
    while (gb != 0) { s1_u128 t = ga % gb; ga = gb; gb = t; }
    an /= ga;
    ad /= ga;
    if (an <= (s1_u128)INT64_MAX && ad <= (s1_u128)INT64_MAX) {
        int64_t rn = num128 < 0 ? -(int64_t)an : (int64_t)an;
        return s1_rat_alloc_owned(s1_bi_sanitize_i64(rn), s1_bi_sanitize_i64((int64_t)ad));
    }
    uint32_t nl[4], dl[4];
    uint32_t nlen = 0u, dlen = 0u;
    s1_u128 tmp = an;
    while (tmp != 0) { nl[nlen++] = (uint32_t)tmp; tmp >>= 32; }
    tmp = ad;
    while (tmp != 0) { dl[dlen++] = (uint32_t)tmp; tmp >>= 32; }
    int64_t rn = s1_bi_from_mag(num128 < 0 ? -1 : 1, nl, nlen);
    int64_t rd = s1_bi_from_mag(1, dl, dlen);
    return s1_rat_alloc_owned(rn, rd);
}
#endif

static int64_t s1_int_from_digits(const char *digs, size_t n, int neg) {
    if (n == 0u) return 0;
    S1Str *s = s1_str_alloc_ascii((int64_t)n);
    memcpy(s->bytes, digs, n);
    int64_t sp = (int64_t)(uintptr_t)s;
    int64_t v = s1_int_from_lit_str(sp);
    s1_rc_drop(sp);
    if (neg && !s1_int_cmp_slow(v, 0, 4)) {
        int64_t nv = s1_int_neg_slow(v);
        s1_int_drop(v);
        v = nv;
    }
    return v;
}

int64_t s1_rat_from_str(int64_t sp) {
    if (sp == 0) return s1_rat_alloc_owned(0, 1);
    const S1Str *s = (const S1Str *)(uintptr_t)sp;
    const char *p = (const char *)s->bytes;
    size_t n = (size_t)s->len;
    size_t i = 0u;
    int neg = 0;
    if (i < n && p[i] == '-') { neg = 1; ++i; }
    else if (i < n && p[i] == '+') { ++i; }
    char *num_buf = (char *)malloc(n + 2u);
    char *den_buf = (char *)malloc(n + 2u);
    if (!num_buf || !den_buf) s1_oom_abort("s1_rat_from_str");
    size_t nl = 0u, dl = 0u, frac_digits = 0u;
    int in_frac = 0, in_den = 0;
    for (; i < n; ++i) {
        char c = p[i];
        if (c == '_' || c == 'r' || c == 'R') continue;
        if (c == '.' && !in_frac && !in_den) { in_frac = 1; continue; }
        if (c == '/' && !in_frac && !in_den) { in_den = 1; continue; }
        if (c >= '0' && c <= '9') {
            if (in_den) den_buf[dl++] = c;
            else { num_buf[nl++] = c; if (in_frac) frac_digits += 1u; }
        }
    }
    int64_t num = s1_int_from_digits(num_buf, nl, neg);
    int64_t den = 1;
    if (in_den && dl > 0u) {
        den = s1_int_from_digits(den_buf, dl, 0);
    } else if (frac_digits > 0u) {
        char *p10 = (char *)malloc(frac_digits + 2u);
        if (!p10) s1_oom_abort("s1_rat_from_str");
        p10[0] = '1';
        memset(p10 + 1, '0', frac_digits);
        den = s1_int_from_digits(p10, frac_digits + 1u, 0);
        free(p10);
    }
    free(num_buf);
    free(den_buf);
    return s1_rat_make_owned(num, den);
}

int64_t s1_rat_neg(int64_t rp) {
    if (!s1_is_heap_ptr(rp)) return s1_rat_alloc_owned(0, 1);
    const S1Rat *r = (const S1Rat *)(uintptr_t)rp;
    int64_t nn = s1_int_neg_slow(r->num);
    int64_t nd = r->den;
    s1_int_dup(nd);
    return s1_rat_alloc_owned(nn, nd);
}

static int64_t s1_rat_addsub(int64_t ap, int64_t bp, int sub) {
    const S1Rat *a = (const S1Rat *)(uintptr_t)ap;
    const S1Rat *b = (const S1Rat *)(uintptr_t)bp;
#if defined(__SIZEOF_INT128__)
    if (!s1_is_bi(a->num) && !s1_is_bi(a->den) && !s1_is_bi(b->num) && !s1_is_bi(b->den) &&
        a->num != INT64_MIN && b->num != INT64_MIN &&
        a->den <= 3037000499LL && b->den <= 3037000499LL &&
        (a->num >= -3037000499LL && a->num <= 3037000499LL) &&
        (b->num >= -3037000499LL && b->num <= 3037000499LL)) {
        s1_i128 t1 = (s1_i128)a->num * (s1_i128)b->den;
        s1_i128 t2 = (s1_i128)b->num * (s1_i128)a->den;
        s1_i128 num = sub ? (t1 - t2) : (t1 + t2);
        s1_i128 den = (s1_i128)a->den * (s1_i128)b->den;
        return s1_rat_from_i128(1, num, den);
    }
#endif
    int64_t p1 = s1_int_mul_slow(a->num, b->den);
    int64_t p2 = s1_int_mul_slow(b->num, a->den);
    int64_t num = sub ? s1_int_sub_slow(p1, p2) : s1_int_add_slow(p1, p2);
    s1_int_drop(p1);
    s1_int_drop(p2);
    int64_t den = s1_int_mul_slow(a->den, b->den);
    return s1_rat_make_owned(num, den);
}

int64_t s1_rat_add(int64_t ap, int64_t bp) { return s1_rat_addsub(ap, bp, 0); }
int64_t s1_rat_sub(int64_t ap, int64_t bp) { return s1_rat_addsub(ap, bp, 1); }

int64_t s1_rat_mul(int64_t ap, int64_t bp) {
    const S1Rat *a = (const S1Rat *)(uintptr_t)ap;
    const S1Rat *b = (const S1Rat *)(uintptr_t)bp;
#if defined(__SIZEOF_INT128__)
    if (!s1_is_bi(a->num) && !s1_is_bi(a->den) && !s1_is_bi(b->num) && !s1_is_bi(b->den) &&
        a->num != INT64_MIN && b->num != INT64_MIN) {
        return s1_rat_from_i128(1, (s1_i128)a->num * (s1_i128)b->num, (s1_i128)a->den * (s1_i128)b->den);
    }
#endif
    int64_t num = s1_int_mul_slow(a->num, b->num);
    int64_t den = s1_int_mul_slow(a->den, b->den);
    return s1_rat_make_owned(num, den);
}

int64_t s1_rat_div(int64_t ap, int64_t bp) {
    const S1Rat *a = (const S1Rat *)(uintptr_t)ap;
    const S1Rat *b = (const S1Rat *)(uintptr_t)bp;
    if (s1_int_cmp_slow(b->num, 0, 4)) __builtin_trap();
#if defined(__SIZEOF_INT128__)
    if (!s1_is_bi(a->num) && !s1_is_bi(a->den) && !s1_is_bi(b->num) && !s1_is_bi(b->den) &&
        a->num != INT64_MIN && b->num != INT64_MIN) {
        return s1_rat_from_i128(1, (s1_i128)a->num * (s1_i128)b->den, (s1_i128)a->den * (s1_i128)b->num);
    }
#endif
    int64_t num = s1_int_mul_slow(a->num, b->den);
    int64_t den = s1_int_mul_slow(a->den, b->num);
    return s1_rat_make_owned(num, den);
}

S1Word s1_rat_div_checked(int64_t ap, int64_t bp, int64_t dbz_tag) {
    const S1Rat *b = (const S1Rat *)(uintptr_t)bp;
    if (s1_int_cmp_slow(b->num, 0, 4)) {
        S1Word w = {dbz_tag, 0};
        return w;
    }
    S1Word w = {0, s1_rat_div(ap, bp)};
    return w;
}

int64_t s1_rat_cmp(int64_t ap, int64_t bp) {
    const S1Rat *a = (const S1Rat *)(uintptr_t)ap;
    const S1Rat *b = (const S1Rat *)(uintptr_t)bp;
#if defined(__SIZEOF_INT128__)
    if (!s1_is_bi(a->num) && !s1_is_bi(a->den) && !s1_is_bi(b->num) && !s1_is_bi(b->den) &&
        a->num != INT64_MIN && b->num != INT64_MIN) {
        s1_i128 lhs = (s1_i128)a->num * (s1_i128)b->den;
        s1_i128 rhs = (s1_i128)b->num * (s1_i128)a->den;
        return lhs < rhs ? -1 : (lhs > rhs ? 1 : 0);
    }
#endif
    int64_t lhs = s1_int_mul_slow(a->num, b->den);
    int64_t rhs = s1_int_mul_slow(b->num, a->den);
    int64_t res = s1_int_cmp_slow(lhs, rhs, 12) ? -1 : (s1_int_cmp_slow(lhs, rhs, 15) ? 1 : 0);
    s1_int_drop(lhs);
    s1_int_drop(rhs);
    return res;
}

int64_t s1_arr_sum_rat(int64_t arr_ptr) {
    const S1Arr *a = arr_ptr != 0 ? (const S1Arr *)(uintptr_t)arr_ptr : g_empty_arr_ptr;
    int64_t acc = s1_rat_alloc_owned(0, 1);
    for (int64_t i = 0; i < a->len; ++i) {
        int64_t nxt = s1_rat_add(acc, s1_arr_at(a, i));
        s1_rc_drop(acc);
        acc = nxt;
    }
    return acc;
}

double s1_rat_to_lowfloat(int64_t rp, int64_t uop);

double s1_rat_to_f64(int64_t rp) {
    if (!s1_is_heap_ptr(rp)) return 0.0;
    const S1Rat *r = (const S1Rat *)(uintptr_t)rp;
    const int64_t LIM53 = (1LL << 53);
    if (!s1_is_bi(r->num) && !s1_is_bi(r->den)
        && r->num >= -LIM53 && r->num <= LIM53
        && r->den > 0 && r->den <= LIM53) {
        return (double)r->num / (double)r->den;
    }
    return s1_rat_to_lowfloat(rp, 0);
}

double s1_rat_to_lowfloat(int64_t rp, int64_t uop) {
    if (!s1_is_heap_ptr(rp)) return 0.0;
    const S1Rat *r = (const S1Rat *)(uintptr_t)rp;
    S1BiView vn, vd;
    s1_bi_view(r->num, &vn);
    s1_bi_view(r->den, &vd);
    if (vn.sign == 0 || vn.len == 0u) return 0.0;
    int exp_bits = 11, mant_bits = 52;
    s1_lowfloat_params(uop, &exp_bits, &mant_bits);
    uint64_t sign = (vn.sign * vd.sign < 0) ? (1ULL << 63) : 0ULL;
    if (vd.sign == 0 || vd.len == 0u) return s1_f64_from_bits((int64_t)(sign | (0x7FFULL << 52)));
    int bn = (int)(vn.len - 1u) * 32 + (31 - __builtin_clz(vn.limbs[vn.len - 1u]));
    int bd = (int)(vd.len - 1u) * 32 + (31 - __builtin_clz(vd.limbs[vd.len - 1u]));
    int e = bn - bd;
    int bias = (1 << (exp_bits - 1)) - 1;
    int min_e = 1 - bias;
    if (e > bias + 1) return s1_f64_from_bits((int64_t)(sign | (0x7FFULL << 52)));
    if (e < min_e - mant_bits - 2) return s1_f64_from_bits((int64_t)sign);
    /* Exact single-step RNE: align scaled |num| and |den| to obtain mant_bits + 1 bits + exact remainder. */
    int64_t an = vn.sign < 0 ? s1_int_neg_slow(r->num) : r->num;
    int own_n = vn.sign < 0;
    int64_t ad = vd.sign < 0 ? s1_int_neg_slow(r->den) : r->den;
    int own_d = vd.sign < 0;
    /* Check if |num| < |den| * 2^e -> decrement e by 1 so 2^e <= |num|/|den| < 2^(e+1). */
    int e0 = e;
    int64_t cmp_l = e0 < 0 ? s1_int_shl(an, -e0) : an;
    int64_t cmp_r = e0 > 0 ? s1_int_shl(ad, e0) : ad;
    if (s1_int_cmp_slow(cmp_l, cmp_r, 12)) e--;
    if (e0 < 0) s1_int_drop(cmp_l);
    if (e0 > 0) s1_int_drop(cmp_r);
    if (e > bias) {
        if (own_n) s1_int_drop(an);
        if (own_d) s1_int_drop(ad);
        return s1_f64_from_bits((int64_t)(sign | (0x7FFULL << 52)));
    }
    int eff_mant = e < min_e ? (mant_bits - (min_e - e)) : mant_bits;
    if (eff_mant < -1) {
        if (own_n) s1_int_drop(an);
        if (own_d) s1_int_drop(ad);
        return s1_f64_from_bits((int64_t)sign);
    }
    int shift = eff_mant - e;
    int64_t snum = shift > 0 ? s1_int_shl(an, shift) : an;
    int64_t sden = shift < 0 ? s1_int_shl(ad, -shift) : ad;
    int64_t qv = s1_int_div_slow(snum, sden);
    int64_t rem = s1_int_mod_slow(snum, sden);
    int64_t rem2 = s1_int_shl(rem, 1);
    int gt_half = s1_int_cmp_slow(rem2, sden, 15) != 0;
    int eq_half = s1_int_cmp_slow(rem2, sden, 4) != 0;
    uint64_t q = (uint64_t)qv;
    if (gt_half || (eq_half && (q & 1u))) q++;
    s1_int_drop(rem2); s1_int_drop(rem); s1_int_drop(qv);
    if (shift > 0) s1_int_drop(snum);
    if (shift < 0) s1_int_drop(sden);
    if (own_n) s1_int_drop(an);
    if (own_d) s1_int_drop(ad);
    if (q == 0u) return s1_f64_from_bits((int64_t)sign);
    if (e < min_e) {
        if (exp_bits == 11 && mant_bits == 52) {
            return s1_f64_from_bits((int64_t)(sign | q));
        }
        int b = 63 - __builtin_clzll(q);
        int fe = (min_e - mant_bits) + b;
        uint64_t ff = (q << (52 - b)) & ((1ULL << 52) - 1u);
        return s1_f64_from_bits((int64_t)(sign | ((uint64_t)(fe + 1023) << 52) | ff));
    }
    if (q == (1ULL << (mant_bits + 1))) { q >>= 1; e++; }
    if (e > bias) return s1_f64_from_bits((int64_t)(sign | (0x7FFULL << 52)));
    uint64_t ff = (q & ((1ULL << mant_bits) - 1u)) << (52 - mant_bits);
    return s1_f64_from_bits((int64_t)(sign | ((uint64_t)(e + 1023) << 52) | ff));
}

/* Exact rational 4-point central difference (exact in Q for all polynomials of degree <= 4). */
static int64_t s1_ad_rat_call1(int64_t fn_ptr, int64_t x_rat) {
    if (!s1_is_heap_ptr(fn_ptr)) return s1_rat_alloc_owned(0, 1);
    s1_rc_dup(x_rat);
    return s1_dyn_call1(fn_ptr, x_rat);
}

static int64_t s1_ad_rat_call2(int64_t fn_ptr, int64_t x_rat, int64_t y_rat) {
    if (!s1_is_heap_ptr(fn_ptr)) return s1_rat_alloc_owned(0, 1);
    s1_rc_dup(x_rat);
    s1_rc_dup(y_rat);
    return s1_dyn_call2(fn_ptr, x_rat, y_rat);
}

static int64_t s1_ad_rat_stencil4(int64_t fm2, int64_t fm1, int64_t fp1, int64_t fp2) {
    int64_t r8 = s1_rat_alloc_owned(8, 1);
    int64_t r12 = s1_rat_alloc_owned(12, 1);
    int64_t d1 = s1_rat_sub(fp1, fm1);
    int64_t t1 = s1_rat_mul(r8, d1);
    int64_t d2 = s1_rat_sub(fm2, fp2);
    int64_t num = s1_rat_add(t1, d2);
    int64_t res = s1_rat_div(num, r12);
    s1_rc_drop(r8); s1_rc_drop(r12); s1_rc_drop(d1); s1_rc_drop(t1); s1_rc_drop(d2); s1_rc_drop(num);
    return res;
}

int64_t s1_ad_grad_rat1(int64_t fn_ptr, int64_t x_rat) {
    int64_t r1 = s1_rat_alloc_owned(1, 1);
    int64_t r2 = s1_rat_alloc_owned(2, 1);
    int64_t xm2 = s1_rat_sub(x_rat, r2), xm1 = s1_rat_sub(x_rat, r1);
    int64_t xp1 = s1_rat_add(x_rat, r1), xp2 = s1_rat_add(x_rat, r2);
    int64_t fm2 = s1_ad_rat_call1(fn_ptr, xm2), fm1 = s1_ad_rat_call1(fn_ptr, xm1);
    int64_t fp1 = s1_ad_rat_call1(fn_ptr, xp1), fp2 = s1_ad_rat_call1(fn_ptr, xp2);
    int64_t res = s1_ad_rat_stencil4(fm2, fm1, fp1, fp2);
    s1_rc_drop(r1); s1_rc_drop(r2);
    s1_rc_drop(xm2); s1_rc_drop(xm1); s1_rc_drop(xp1); s1_rc_drop(xp2);
    s1_rc_drop(fm2); s1_rc_drop(fm1); s1_rc_drop(fp1); s1_rc_drop(fp2);
    return res;
}

int64_t s1_ad_grad_rat2(int64_t fn_ptr, int64_t x_rat, int64_t y_rat) {
    int64_t r1 = s1_rat_alloc_owned(1, 1);
    int64_t r2 = s1_rat_alloc_owned(2, 1);
    int64_t xm2 = s1_rat_sub(x_rat, r2), xm1 = s1_rat_sub(x_rat, r1);
    int64_t xp1 = s1_rat_add(x_rat, r1), xp2 = s1_rat_add(x_rat, r2);
    int64_t fxm2 = s1_ad_rat_call2(fn_ptr, xm2, y_rat), fxm1 = s1_ad_rat_call2(fn_ptr, xm1, y_rat);
    int64_t fxp1 = s1_ad_rat_call2(fn_ptr, xp1, y_rat), fxp2 = s1_ad_rat_call2(fn_ptr, xp2, y_rat);
    int64_t gx = s1_ad_rat_stencil4(fxm2, fxm1, fxp1, fxp2);
    int64_t ym2 = s1_rat_sub(y_rat, r2), ym1 = s1_rat_sub(y_rat, r1);
    int64_t yp1 = s1_rat_add(y_rat, r1), yp2 = s1_rat_add(y_rat, r2);
    int64_t fym2 = s1_ad_rat_call2(fn_ptr, x_rat, ym2), fym1 = s1_ad_rat_call2(fn_ptr, x_rat, ym1);
    int64_t fyp1 = s1_ad_rat_call2(fn_ptr, x_rat, yp1), fyp2 = s1_ad_rat_call2(fn_ptr, x_rat, yp2);
    int64_t gy = s1_ad_rat_stencil4(fym2, fym1, fyp1, fyp2);
    s1_rc_drop(r1); s1_rc_drop(r2);
    s1_rc_drop(xm2); s1_rc_drop(xm1); s1_rc_drop(xp1); s1_rc_drop(xp2);
    s1_rc_drop(fxm2); s1_rc_drop(fxm1); s1_rc_drop(fxp1); s1_rc_drop(fxp2);
    s1_rc_drop(ym2); s1_rc_drop(ym1); s1_rc_drop(yp1); s1_rc_drop(yp2);
    s1_rc_drop(fym2); s1_rc_drop(fym1); s1_rc_drop(fyp1); s1_rc_drop(fyp2);
    int64_t tup = s1_box_alloc(2, 3);
    int64_t *ws = (int64_t *)(uintptr_t)tup;
    ws[0] = gx;
    ws[1] = gy;
    return tup;
}

typedef int64_t (*S1CloFn6)(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);

static int64_t s1_compile_thunk1(int64_t env_ptr, int64_t d0, int64_t d1, int64_t d2, int64_t d3) {
    const int64_t *env = (const int64_t *)(uintptr_t)env_ptr;
    const int64_t *inner = (const int64_t *)(uintptr_t)env[0];
    const int64_t *sbox = (const int64_t *)(uintptr_t)env[1];
    S1CloFn6 fn = (S1CloFn6)(uintptr_t)inner[0];
    int64_t inner_env = inner[1];
    int64_t s0 = sbox[0];
    int64_t smask = env[2];
    if (inner_env != 0) s1_rc_dup(inner_env);
    s1_dup_elem(s0, (uint32_t)(smask & 1));
    s1_rc_drop(env_ptr);
    return fn(inner_env, s0, d0, d1, d2, d3);
}

static int64_t s1_compile_thunk2(int64_t env_ptr, int64_t d0, int64_t d1, int64_t d2) {
    const int64_t *env = (const int64_t *)(uintptr_t)env_ptr;
    const int64_t *inner = (const int64_t *)(uintptr_t)env[0];
    const int64_t *sbox = (const int64_t *)(uintptr_t)env[1];
    S1CloFn6 fn = (S1CloFn6)(uintptr_t)inner[0];
    int64_t inner_env = inner[1];
    int64_t s0 = sbox[0], s1 = sbox[1];
    int64_t smask = env[2];
    if (inner_env != 0) s1_rc_dup(inner_env);
    s1_dup_elem(s0, (uint32_t)(smask & 1));
    s1_dup_elem(s1, (uint32_t)((smask >> 1) & 1));
    s1_rc_drop(env_ptr);
    return fn(inner_env, s0, s1, d0, d1, d2);
}

static int64_t s1_compile_thunk3(int64_t env_ptr, int64_t d0, int64_t d1) {
    const int64_t *env = (const int64_t *)(uintptr_t)env_ptr;
    const int64_t *inner = (const int64_t *)(uintptr_t)env[0];
    const int64_t *sbox = (const int64_t *)(uintptr_t)env[1];
    S1CloFn6 fn = (S1CloFn6)(uintptr_t)inner[0];
    int64_t inner_env = inner[1];
    int64_t s0 = sbox[0], s1 = sbox[1], s2 = sbox[2];
    int64_t smask = env[2];
    if (inner_env != 0) s1_rc_dup(inner_env);
    s1_dup_elem(s0, (uint32_t)(smask & 1));
    s1_dup_elem(s1, (uint32_t)((smask >> 1) & 1));
    s1_dup_elem(s2, (uint32_t)((smask >> 2) & 1));
    s1_rc_drop(env_ptr);
    return fn(inner_env, s0, s1, s2, d0, d1);
}

static int64_t s1_compile_thunk4(int64_t env_ptr, int64_t d0) {
    const int64_t *env = (const int64_t *)(uintptr_t)env_ptr;
    const int64_t *inner = (const int64_t *)(uintptr_t)env[0];
    const int64_t *sbox = (const int64_t *)(uintptr_t)env[1];
    S1CloFn6 fn = (S1CloFn6)(uintptr_t)inner[0];
    int64_t inner_env = inner[1];
    int64_t s0 = sbox[0], s1 = sbox[1], s2 = sbox[2], s3 = sbox[3];
    int64_t smask = env[2];
    if (inner_env != 0) s1_rc_dup(inner_env);
    s1_dup_elem(s0, (uint32_t)(smask & 1));
    s1_dup_elem(s1, (uint32_t)((smask >> 1) & 1));
    s1_dup_elem(s2, (uint32_t)((smask >> 2) & 1));
    s1_dup_elem(s3, (uint32_t)((smask >> 3) & 1));
    s1_rc_drop(env_ptr);
    return fn(inner_env, s0, s1, s2, s3, d0);
}

static int64_t s1_compile_thunk5(int64_t env_ptr) {
    const int64_t *env = (const int64_t *)(uintptr_t)env_ptr;
    const int64_t *inner = (const int64_t *)(uintptr_t)env[0];
    const int64_t *sbox = (const int64_t *)(uintptr_t)env[1];
    S1CloFn6 fn = (S1CloFn6)(uintptr_t)inner[0];
    int64_t inner_env = inner[1];
    int64_t s0 = sbox[0], s1 = sbox[1], s2 = sbox[2], s3 = sbox[3], s4 = sbox[4];
    int64_t smask = env[2];
    if (inner_env != 0) s1_rc_dup(inner_env);
    s1_dup_elem(s0, (uint32_t)(smask & 1));
    s1_dup_elem(s1, (uint32_t)((smask >> 1) & 1));
    s1_dup_elem(s2, (uint32_t)((smask >> 2) & 1));
    s1_dup_elem(s3, (uint32_t)((smask >> 3) & 1));
    s1_dup_elem(s4, (uint32_t)((smask >> 4) & 1));
    s1_rc_drop(env_ptr);
    return fn(inner_env, s0, s1, s2, s3, s4);
}

int64_t s1_compile_partial(int64_t clo_ptr, int64_t static_box, int64_t n_static, int64_t static_rc_mask) {
    if (n_static <= 0) {
        s1_rc_dup(clo_ptr);
        return clo_ptr;
    }
    s1_rc_dup(clo_ptr);
    if (static_box != 0) s1_rc_dup(static_box);
    int64_t env = s1_box_alloc(3, 3);
    int64_t *ew = (int64_t *)(uintptr_t)env;
    ew[0] = clo_ptr;
    ew[1] = static_box;
    ew[2] = static_rc_mask & 31;
    void *tfn = (void *)s1_compile_thunk1;
    if (n_static == 2) tfn = (void *)s1_compile_thunk2;
    else if (n_static == 3) tfn = (void *)s1_compile_thunk3;
    else if (n_static == 4) tfn = (void *)s1_compile_thunk4;
    else if (n_static >= 5) tfn = (void *)s1_compile_thunk5;
    return s1_box_pair_rc((int64_t)(uintptr_t)tfn, env, S1_PAIR_W1_RC);
}

/* --- ZABI v1 Dynamic-Library Loading, Shared Perceus Context, and RELRO Primitives --- */
#define ZED_RT_CTX_V1_MAGIC   0x5A41424931000001ULL
#define ZED_RT_CTX_V1_VERSION 1ULL
#define S1_DL_ERR_CAP         1024u

#if defined(_MSC_VER)
#define S1_DL_TLS __declspec(thread)
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L && !defined(__STDC_NO_THREADS__) && !defined(__wasm__)
#define S1_DL_TLS _Thread_local
#elif (defined(__GNUC__) || defined(__clang__)) && !defined(__wasm__)
#define S1_DL_TLS __thread
#else
#define S1_DL_TLS
#endif

static S1_DL_TLS char g_s1_dl_err[S1_DL_ERR_CAP];

static void s1_dl_set_error(const char *msg) {
    if (msg == NULL || msg[0] == '\0') {
        g_s1_dl_err[0] = '\0';
        return;
    }
    size_t n = strlen(msg);
    if (n >= S1_DL_ERR_CAP) n = S1_DL_ERR_CAP - 1u;
    memcpy(g_s1_dl_err, msg, n);
    g_s1_dl_err[n] = '\0';
}

#if !defined(__wasm__)
static void s1_dl_clear_error(void) { g_s1_dl_err[0] = '\0'; }
#endif

#if defined(_WIN32) && !defined(__wasm__)
static void s1_dl_set_win32_error(DWORD err_code) {
    wchar_t wmsg[512];
    DWORD n = FormatMessageW(
        FORMAT_MESSAGE_FROM_SYSTEM | FORMAT_MESSAGE_IGNORE_INSERTS,
        NULL, err_code, 0, wmsg, (DWORD)(sizeof(wmsg) / sizeof(wmsg[0])), NULL);
    if (n == 0u) {
        snprintf(g_s1_dl_err, S1_DL_ERR_CAP, "win32 error %lu", (unsigned long)err_code);
        return;
    }
    while (n > 0u && (wmsg[n - 1u] == L'\r' || wmsg[n - 1u] == L'\n')) {
        wmsg[--n] = L'\0';
    }
    int wrote = WideCharToMultiByte(
        CP_UTF8, 0, wmsg, (int)n, g_s1_dl_err, (int)(S1_DL_ERR_CAP - 1u), NULL, NULL);
    if (wrote > 0) g_s1_dl_err[wrote] = '\0';
    else snprintf(g_s1_dl_err, S1_DL_ERR_CAP, "win32 error %lu", (unsigned long)err_code);
}
#endif

void s1_rc_inc(int64_t p_i64) { s1_rc_dup(p_i64); }

int64_t s1_arr_new(void) { return s1_arr_empty(); }

static int64_t s1_zabi_str_from_raw(const uint8_t *bytes, int64_t len) {
    if (bytes == NULL || len <= 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    int u8 = s1_valid_utf8(bytes, len);
    if (u8 != 0) {
        S1Str *s = (u8 == 2) ? s1_str_alloc_ascii(len) : s1_str_alloc(len);
        memcpy(s->bytes, bytes, (size_t)len);
        return (int64_t)(uintptr_t)s;
    }
    /* Lossy UTF-8 sanitization: preserve valid multi-byte sequences, replace invalid bytes with U+FFFD. */
    size_t n = (size_t)len;
    size_t out_len = 0u;
    size_t i = 0u;
    while (i < n) {
        uint8_t b0 = bytes[i];
        if (b0 < 0x80u) {
            out_len += 1u; i += 1u;
        } else if (b0 >= 0xC2u && b0 <= 0xDFu && i + 1u < n && (bytes[i + 1u] & 0xC0u) == 0x80u) {
            out_len += 2u; i += 2u;
        } else if (b0 >= 0xE0u && b0 <= 0xEFu && i + 2u < n
                   && (bytes[i + 1u] & 0xC0u) == 0x80u && (bytes[i + 2u] & 0xC0u) == 0x80u
                   && !(b0 == 0xE0u && bytes[i + 1u] < 0xA0u)
                   && !(b0 == 0xEDu && bytes[i + 1u] >= 0xA0u)) {
            out_len += 3u; i += 3u;
        } else if (b0 >= 0xF0u && b0 <= 0xF4u && i + 3u < n
                   && (bytes[i + 1u] & 0xC0u) == 0x80u && (bytes[i + 2u] & 0xC0u) == 0x80u
                   && (bytes[i + 3u] & 0xC0u) == 0x80u
                   && !(b0 == 0xF0u && bytes[i + 1u] < 0x90u)
                   && !(b0 == 0xF4u && bytes[i + 1u] >= 0x90u)) {
            out_len += 4u; i += 4u;
        } else {
            if (out_len > (size_t)INT64_MAX - 3u) s1_oom_abort("s1_zabi_str_from_raw");
            out_len += 3u; i += 1u;
        }
    }
    S1Str *s = s1_str_alloc((int64_t)out_len);
    size_t pos = 0u;
    i = 0u;
    while (i < n) {
        uint8_t b0 = bytes[i];
        if (b0 < 0x80u) {
            s->bytes[pos++] = b0; i += 1u;
        } else if (b0 >= 0xC2u && b0 <= 0xDFu && i + 1u < n && (bytes[i + 1u] & 0xC0u) == 0x80u) {
            s->bytes[pos++] = b0; s->bytes[pos++] = bytes[i + 1u]; i += 2u;
        } else if (b0 >= 0xE0u && b0 <= 0xEFu && i + 2u < n
                   && (bytes[i + 1u] & 0xC0u) == 0x80u && (bytes[i + 2u] & 0xC0u) == 0x80u
                   && !(b0 == 0xE0u && bytes[i + 1u] < 0xA0u)
                   && !(b0 == 0xEDu && bytes[i + 1u] >= 0xA0u)) {
            s->bytes[pos++] = b0; s->bytes[pos++] = bytes[i + 1u]; s->bytes[pos++] = bytes[i + 2u]; i += 3u;
        } else if (b0 >= 0xF0u && b0 <= 0xF4u && i + 3u < n
                   && (bytes[i + 1u] & 0xC0u) == 0x80u && (bytes[i + 2u] & 0xC0u) == 0x80u
                   && (bytes[i + 3u] & 0xC0u) == 0x80u
                   && !(b0 == 0xF0u && bytes[i + 1u] < 0x90u)
                   && !(b0 == 0xF4u && bytes[i + 1u] >= 0x90u)) {
            s->bytes[pos++] = b0; s->bytes[pos++] = bytes[i + 1u];
            s->bytes[pos++] = bytes[i + 2u]; s->bytes[pos++] = bytes[i + 3u]; i += 4u;
        } else {
            s->bytes[pos++] = 0xEFu; s->bytes[pos++] = 0xBFu; s->bytes[pos++] = 0xBDu; i += 1u;
        }
    }
    return (int64_t)(uintptr_t)s;
}

#if !defined(__wasm__)
static int64_t s1_zabi_arr_len(int64_t a_ptr) {
    if (a_ptr == 0) return 0;
    s1_strict_check_kind(a_ptr, S1_KIND_ARR, "s1_zabi_arr_len");
    return ((const S1Arr *)(uintptr_t)a_ptr)->len;
}

static int64_t s1_zabi_live_objects(void) { return s1_exact_live_objects(); }

static int64_t s1_zabi_bytes_from_raw(const uint8_t *bytes, int64_t len) {
    if (bytes == NULL || len <= 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    S1Str *s = s1_str_alloc(len);
    memcpy(s->bytes, bytes, (size_t)len);
    s1_str_finalize_ascii(s);
    return (int64_t)(uintptr_t)s;
}
#endif

typedef struct ZedRtContextV1 {
    uint64_t magic;
    uint64_t version;
    uint64_t struct_size;
    uint64_t rc_layout_version;
    uint64_t rc_hdr_bytes;
    uint64_t flags;
    int64_t (*box_alloc)(int64_t nwords, int64_t ptr_mask48);
    int64_t (*box_alloc_big)(int64_t nwords, int64_t rodata_bm_ptr);
    int64_t (*heap_alloc)(int64_t nbytes);
    void    (*rc_inc)(int64_t p_i64);
    void    (*rc_dup)(int64_t p_i64);
    void    (*rc_drop)(int64_t p_i64);
    S1Word  (*str_from_bytes)(int64_t bs_ptr, int64_t bad_tag);
    int64_t (*str_from_raw)(const uint8_t *bytes, int64_t len);
    int64_t (*bytes_from_raw)(const uint8_t *bytes, int64_t len);
    int64_t (*str_concat)(int64_t a_ptr, int64_t b_ptr);
    int64_t (*arr_new)(void);
    int64_t (*arr_push_rc)(int64_t a_ptr, int64_t val, int64_t elem_rc_i);
    int64_t (*arr_len)(int64_t a_ptr);
    int64_t (*live_objects)(void);
} ZedRtContextV1;

#if !defined(__wasm__)
static const ZedRtContextV1 g_s1_rt_ctx_v1 = {
    ZED_RT_CTX_V1_MAGIC,
    ZED_RT_CTX_V1_VERSION,
    (uint64_t)sizeof(ZedRtContextV1),
    1ULL,
    (uint64_t)sizeof(S1RcHdr),
    0ULL,
    s1_box_alloc,
    s1_box_alloc_big,
    s1_heap_alloc,
    s1_rc_inc,
    s1_rc_dup,
    s1_rc_drop,
    s1_str_from_bytes,
    s1_zabi_str_from_raw,
    s1_zabi_bytes_from_raw,
    s1_str_concat,
    s1_arr_new,
    s1_arr_push_rc,
    s1_zabi_arr_len,
    s1_zabi_live_objects
};
#endif

int64_t s1_rt_context_ptr(void) {
#if defined(__wasm__)
    return 0;
#else
    return (int64_t)(uintptr_t)&g_s1_rt_ctx_v1;
#endif
}

int64_t s1_cstr_to_utf8(int64_t cstr_ptr) {
    if (cstr_ptr == 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    const char *cs = (const char *)(uintptr_t)cstr_ptr;
    size_t n = strlen(cs);
    if (n == 0u || n > (size_t)INT64_MAX) return (int64_t)(uintptr_t)g_empty_str_ptr;
    return s1_zabi_str_from_raw((const uint8_t *)cs, (int64_t)n);
}

int64_t s1_os_getenv(int64_t name_ptr) {
#if defined(__wasm__)
    (void)name_ptr;
    return (int64_t)(uintptr_t)g_empty_str_ptr;
#else
    if (name_ptr == 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    const S1Str *nm = s1_as_str(name_ptr);
    if (nm->len <= 0 || memchr(nm->bytes, 0, (size_t)nm->len) != NULL) {
        return (int64_t)(uintptr_t)g_empty_str_ptr;
    }
    char stk[256];
    char *cname = s1_cpath_copy(nm, stk, sizeof(stk));
    if (cname == NULL) return (int64_t)(uintptr_t)g_empty_str_ptr;
    const char *val = getenv(cname);
    if (cname != stk) free(cname);
    if (val == NULL || val[0] == '\0') return (int64_t)(uintptr_t)g_empty_str_ptr;
    return s1_zabi_str_from_raw((const uint8_t *)val, (int64_t)strlen(val));
#endif
}

int64_t s1_os_path_exists(int64_t path_ptr) {
#if defined(__wasm__)
    (void)path_ptr;
    return 0;
#else
    if (path_ptr == 0) return 0;
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) return 0;
    char stk[512];
    char *cpath = s1_cpath_copy(p, stk, sizeof(stk));
    if (cpath == NULL) return 0;
    int rc = s1_os_stat_path(cpath);
    if (cpath != stk) free(cpath);
    return rc == 0 ? 1 : 0;
#endif
}

int64_t s1_getcwd(void) {
#if defined(__wasm__)
    return (int64_t)(uintptr_t)g_empty_str_ptr;
#elif defined(_WIN32)
    wchar_t wbuf[4096];
    if (_wgetcwd(wbuf, 4096) == NULL) return (int64_t)(uintptr_t)g_empty_str_ptr;
    int need = WideCharToMultiByte(CP_UTF8, 0, wbuf, -1, NULL, 0, NULL, NULL);
    if (need <= 1) return (int64_t)(uintptr_t)g_empty_str_ptr;
    char stk[4096];
    char *out = ((size_t)need <= sizeof(stk)) ? stk : (char *)malloc((size_t)need);
    if (out == NULL) return (int64_t)(uintptr_t)g_empty_str_ptr;
    int got = WideCharToMultiByte(CP_UTF8, 0, wbuf, -1, out, need, NULL, NULL);
    int64_t res = (got > 1)
        ? s1_zabi_str_from_raw((const uint8_t *)out, (int64_t)(got - 1))
        : (int64_t)(uintptr_t)g_empty_str_ptr;
    if (out != stk) free(out);
    return res;
#else
    char buf[4096];
    if (getcwd(buf, sizeof(buf)) == NULL) return (int64_t)(uintptr_t)g_empty_str_ptr;
    size_t n = strlen(buf);
    if (n == 0u || n > (size_t)INT64_MAX) return (int64_t)(uintptr_t)g_empty_str_ptr;
    return s1_zabi_str_from_raw((const uint8_t *)buf, (int64_t)n);
#endif
}

int64_t s1_unlink(int64_t path_ptr) {
#if defined(__wasm__)
    (void)path_ptr;
    g_s1_last_io_errno = ENOSYS;
    return -1;
#else
    if (path_ptr == 0) { g_s1_last_io_errno = ENOENT; return -1; }
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) {
        g_s1_last_io_errno = ENOENT;
        return -1;
    }
    char stk[512];
    char *cpath = s1_cpath_copy(p, stk, sizeof(stk));
    if (cpath == NULL) { g_s1_last_io_errno = ENOMEM; return -1; }
#if defined(_WIN32)
    wchar_t wstk[512];
    wchar_t *wp = s1_win32_utf8_to_wide(cpath, wstk, 512u);
    int rc = (wp != NULL) ? _wunlink(wp) : -1;
    int err = (rc == 0) ? 0 : (wp == NULL ? EINVAL : (errno != 0 ? errno : EIO));
    if (wp != NULL && wp != wstk) free(wp);
#else
    int rc = unlink(cpath);
    int err = (rc == 0) ? 0 : (errno != 0 ? errno : EIO);
#endif
    if (cpath != stk) free(cpath);
    g_s1_last_io_errno = err;
    return rc == 0 ? 0 : -1;
#endif
}

int64_t s1_rename(int64_t old_ptr, int64_t new_ptr) {
#if defined(__wasm__)
    (void)old_ptr;
    (void)new_ptr;
    g_s1_last_io_errno = ENOSYS;
    return -1;
#else
    if (old_ptr == 0 || new_ptr == 0) { g_s1_last_io_errno = ENOENT; return -1; }
    const S1Str *op = s1_as_str(old_ptr);
    const S1Str *np = s1_as_str(new_ptr);
    if (op->len <= 0 || np->len <= 0 ||
        memchr(op->bytes, 0, (size_t)op->len) != NULL ||
        memchr(np->bytes, 0, (size_t)np->len) != NULL) {
        g_s1_last_io_errno = ENOENT;
        return -1;
    }
    char ostk[512], nstk[512];
    char *oc = s1_cpath_copy(op, ostk, sizeof(ostk));
    char *nc = oc != NULL ? s1_cpath_copy(np, nstk, sizeof(nstk)) : NULL;
    if (oc == NULL || nc == NULL) {
        if (nc != NULL && nc != nstk) free(nc);
        if (oc != NULL && oc != ostk) free(oc);
        g_s1_last_io_errno = ENOMEM;
        return -1;
    }
#if defined(_WIN32)
    wchar_t wostk[512], wnstk[512];
    wchar_t *wo = s1_win32_utf8_to_wide(oc, wostk, 512u);
    wchar_t *wn = wo != NULL ? s1_win32_utf8_to_wide(nc, wnstk, 512u) : NULL;
    int rc = (wo != NULL && wn != NULL && MoveFileExW(wo, wn, MOVEFILE_REPLACE_EXISTING)) ? 0 : -1;
    int err = (rc == 0) ? 0 : EIO;
    if (wn != NULL && wn != wnstk) free(wn);
    if (wo != NULL && wo != wostk) free(wo);
#else
    int rc = rename(oc, nc);
    int err = (rc == 0) ? 0 : (errno != 0 ? errno : EIO);
#endif
    if (nc != nstk) free(nc);
    if (oc != ostk) free(oc);
    g_s1_last_io_errno = err;
    return rc == 0 ? 0 : -1;
#endif
}

int64_t s1_chmod(int64_t path_ptr, int64_t mode) {
#if defined(__wasm__)
    (void)path_ptr;
    (void)mode;
    g_s1_last_io_errno = ENOSYS;
    return -1;
#elif defined(_WIN32)
    (void)mode;
    int ok = s1_os_path_exists(path_ptr) == 1;
    g_s1_last_io_errno = ok ? 0 : ENOENT;
    return ok ? 0 : -1;
#else
    if (path_ptr == 0) { g_s1_last_io_errno = ENOENT; return -1; }
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) {
        g_s1_last_io_errno = ENOENT;
        return -1;
    }
    char stk[512];
    char *cpath = s1_cpath_copy(p, stk, sizeof(stk));
    if (cpath == NULL) { g_s1_last_io_errno = ENOMEM; return -1; }
    int rc = chmod(cpath, (mode_t)(mode & 07777LL));
    int err = (rc == 0) ? 0 : (errno != 0 ? errno : EIO);
    if (cpath != stk) free(cpath);
    g_s1_last_io_errno = err;
    return rc == 0 ? 0 : -1;
#endif
}

int64_t s1_getpid(void) {
#if defined(_WIN32)
    return (int64_t)GetCurrentProcessId();
#elif defined(__wasm__)
    return 1;
#else
    return (int64_t)getpid();
#endif
}

int64_t s1_system(int64_t cmd_ptr) {
#if defined(__wasm__)
    (void)cmd_ptr;
    return -1;
#else
    if (cmd_ptr == 0) return -1;
    const S1Str *c = s1_as_str(cmd_ptr);
    if (c->len < 0 || (c->len > 0 && memchr(c->bytes, 0, (size_t)c->len) != NULL)) return -1;
    char stk[1024];
    char *ccmd = s1_cpath_copy(c, stk, sizeof(stk));
    if (ccmd == NULL) return -1;
    int st = system(ccmd);
    if (ccmd != stk) free(ccmd);
#if defined(_WIN32)
    return (int64_t)st;
#else
    if (st < 0) return -1;
    if (WIFEXITED(st)) return (int64_t)WEXITSTATUS(st);
    if (WIFSIGNALED(st)) return -(int64_t)WTERMSIG(st);
    return -1;
#endif
#endif
}

int64_t s1_stat_size(int64_t path_ptr) {
#if defined(__wasm__)
    (void)path_ptr;
    return -1;
#else
    if (path_ptr == 0) return -1;
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) return -1;
    char stk[512];
    char *cpath = s1_cpath_copy(p, stk, sizeof(stk));
    if (cpath == NULL) return -1;
#if defined(_WIN32)
    wchar_t wstk[512];
    wchar_t *wp = s1_win32_utf8_to_wide(cpath, wstk, 512u);
    struct _stat64 st;
    int rc = (wp != NULL) ? _wstat64(wp, &st) : -1;
    if (wp != NULL && wp != wstk) free(wp);
#else
    struct stat st;
    int rc = stat(cpath, &st);
#endif
    if (cpath != stk) free(cpath);
    return rc == 0 ? (int64_t)st.st_size : -1;
#endif
}

int64_t s1_fs_read_slice(int64_t path_ptr, int64_t offset, int64_t max_len) {
#if defined(__wasm__)
    (void)path_ptr;
    (void)offset;
    (void)max_len;
    g_s1_last_io_errno = ENOSYS;
    return 0;
#else
    if (path_ptr == 0 || offset < 0) { g_s1_last_io_errno = EINVAL; return 0; }
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) {
        g_s1_last_io_errno = ENOENT;
        return 0;
    }
    char stk[512];
    char *cpath = s1_cpath_copy(p, stk, sizeof(stk));
    if (cpath == NULL) { g_s1_last_io_errno = ENOMEM; return 0; }
#if defined(_WIN32)
    wchar_t wstk[512];
    wchar_t *wp = s1_win32_utf8_to_wide(cpath, wstk, 512u);
    FILE *fp = (wp != NULL) ? _wfopen(wp, L"rb") : NULL;
    int oerr = (fp == NULL) ? (wp == NULL ? EINVAL : (errno != 0 ? errno : EIO)) : 0;
    if (wp != NULL && wp != wstk) free(wp);
#else
    FILE *fp = fopen(cpath, "rb");
    int oerr = (fp == NULL) ? (errno != 0 ? errno : EIO) : 0;
#endif
    if (cpath != stk) free(cpath);
    if (fp == NULL) { g_s1_last_io_errno = oerr; return 0; }
    if (max_len <= 0) {
        (void)fclose(fp);
        g_s1_last_io_errno = 0;
        return (int64_t)(uintptr_t)g_empty_str_ptr;
    }
    size_t want = max_len > 16777216 ? 16777216u : (size_t)max_len;
#if defined(_WIN32)
    int seek_rc = _fseeki64(fp, (__int64)offset, SEEK_SET);
#else
    int seek_rc = fseeko(fp, (off_t)offset, SEEK_SET);
#endif
    if (seek_rc != 0) {
        g_s1_last_io_errno = errno != 0 ? errno : EIO;
        (void)fclose(fp);
        return 0;
    }
    uint8_t bstk[4096];
    uint8_t *buf = want <= sizeof(bstk) ? bstk : (uint8_t *)malloc(want);
    if (buf == NULL) { (void)fclose(fp); g_s1_last_io_errno = ENOMEM; return 0; }
    size_t got = 0u;
    int rerr = 0;
    while (got < want) {
        size_t nr = fread(buf + got, 1u, want - got, fp);
        if (nr == 0u) {
            if (ferror(fp)) rerr = errno != 0 ? errno : EIO;
            break;
        }
        got += nr;
    }
    (void)fclose(fp);
    int64_t out = rerr != 0 ? 0 : s1_zabi_bytes_from_raw(buf, (int64_t)got);
    if (buf != bstk) free(buf);
    g_s1_last_io_errno = rerr;
    return out;
#endif
}

int64_t s1_dl_open(int64_t path_ptr) {
#if defined(__wasm__)
    (void)path_ptr;
    s1_dl_set_error("s1_dl_open unsupported on wasm");
    return 0;
#else
    if (path_ptr == 0) {
        s1_dl_set_error("s1_dl_open: empty or null path");
        return 0;
    }
    const S1Str *p = s1_as_str(path_ptr);
    if (p->len <= 0 || memchr(p->bytes, 0, (size_t)p->len) != NULL) {
        s1_dl_set_error("s1_dl_open: invalid path");
        return 0;
    }
    char stk[512];
    char *cpath = s1_cpath_copy(p, stk, sizeof(stk));
    if (cpath == NULL) {
        s1_dl_set_error("s1_dl_open: out of memory");
        return 0;
    }
#if defined(_WIN32)
    int wneed = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, cpath, -1, NULL, 0);
    if (wneed <= 0) {
        if (cpath != stk) free(cpath);
        s1_dl_set_win32_error(GetLastError());
        return 0;
    }
    wchar_t wstk[512];
    wchar_t *wpath = ((size_t)wneed <= sizeof(wstk) / sizeof(wstk[0]))
        ? wstk
        : (wchar_t *)malloc((size_t)wneed * sizeof(wchar_t));
    if (wpath == NULL) {
        if (cpath != stk) free(cpath);
        s1_dl_set_error("s1_dl_open: out of memory");
        return 0;
    }
    int wgot = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, cpath, -1, wpath, wneed);
    if (cpath != stk) free(cpath);
    if (wgot <= 0) {
        if (wpath != wstk) free(wpath);
        s1_dl_set_win32_error(GetLastError());
        return 0;
    }
    HMODULE h = LoadLibraryExW(wpath, NULL, LOAD_WITH_ALTERED_SEARCH_PATH);
    if (wpath != wstk) free(wpath);
    if (h == NULL) {
        s1_dl_set_win32_error(GetLastError());
        return 0;
    }
    s1_dl_clear_error();
    return (int64_t)(uintptr_t)h;
#else
    (void)dlerror();
    void *h = dlopen(cpath, RTLD_NOW | RTLD_LOCAL);
    if (cpath != stk) free(cpath);
    if (h == NULL) {
        const char *e = dlerror();
        s1_dl_set_error(e != NULL ? e : "dlopen failed");
        return 0;
    }
    s1_dl_clear_error();
    return (int64_t)(uintptr_t)h;
#endif
#endif
}

int64_t s1_dl_sym(int64_t handle, int64_t sym_ptr) {
#if defined(__wasm__)
    (void)handle;
    (void)sym_ptr;
    s1_dl_set_error("s1_dl_sym unsupported on wasm");
    return 0;
#else
    if (handle == 0) {
        s1_dl_set_error("s1_dl_sym: null library handle");
        return 0;
    }
    if (sym_ptr == 0) {
        s1_dl_set_error("s1_dl_sym: empty or null symbol");
        return 0;
    }
    const S1Str *s = s1_as_str(sym_ptr);
    if (s->len <= 0 || memchr(s->bytes, 0, (size_t)s->len) != NULL) {
        s1_dl_set_error("s1_dl_sym: invalid symbol name");
        return 0;
    }
    char stk[256];
    char *csym = s1_cpath_copy(s, stk, sizeof(stk));
    if (csym == NULL) {
        s1_dl_set_error("s1_dl_sym: out of memory");
        return 0;
    }
#if defined(_WIN32)
    FARPROC p = GetProcAddress((HMODULE)(uintptr_t)handle, csym);
    if (csym != stk) free(csym);
    if (p == NULL) {
        s1_dl_set_win32_error(GetLastError());
        return 0;
    }
    s1_dl_clear_error();
    uintptr_t addr = 0u;
    memcpy(&addr, &p, sizeof(addr));
    return (int64_t)addr;
#else
    (void)dlerror();
    void *p = dlsym((void *)(uintptr_t)handle, csym);
    const char *e = dlerror();
    if (csym != stk) free(csym);
    if (e != NULL || p == NULL) {
        s1_dl_set_error(e != NULL ? e : "symbol not found");
        return 0;
    }
    s1_dl_clear_error();
    return (int64_t)(uintptr_t)p;
#endif
#endif
}

int64_t s1_dl_close(int64_t handle) {
#if defined(__wasm__)
    (void)handle;
    s1_dl_set_error("s1_dl_close unsupported on wasm");
    return -1;
#else
    if (handle == 0) {
        s1_dl_set_error("s1_dl_close: null library handle");
        return -1;
    }
#if defined(_WIN32)
    if (!FreeLibrary((HMODULE)(uintptr_t)handle)) {
        s1_dl_set_win32_error(GetLastError());
        return -1;
    }
    s1_dl_clear_error();
    return 0;
#else
    (void)dlerror();
    if (dlclose((void *)(uintptr_t)handle) != 0) {
        const char *e = dlerror();
        s1_dl_set_error(e != NULL ? e : "dlclose failed");
        return -1;
    }
    s1_dl_clear_error();
    return 0;
#endif
#endif
}

int64_t s1_dl_last_error(void) {
    if (g_s1_dl_err[0] == '\0') return (int64_t)(uintptr_t)g_empty_str_ptr;
    return s1_zabi_str_from_raw((const uint8_t *)g_s1_dl_err, (int64_t)strlen(g_s1_dl_err));
}

typedef int64_t (*S1ZabiInitFn)(int64_t ctx_ptr);
typedef int64_t (*S1ZabiBackendV1Fn)(int64_t ctx_ptr, int64_t req_bytes_ptr);

int64_t s1_zabi_call_init(int64_t fn_ptr, int64_t ctx_ptr) {
#if defined(__wasm__)
    (void)fn_ptr;
    (void)ctx_ptr;
    s1_dl_set_error("s1_zabi_call_init unsupported on wasm");
    return -1;
#else
    if (fn_ptr == 0) {
        s1_dl_set_error("s1_zabi_call_init: null function pointer");
        return -1;
    }
    int64_t eff_ctx = ctx_ptr != 0 ? ctx_ptr : s1_rt_context_ptr();
    S1ZabiInitFn fn = NULL;
    uintptr_t addr = (uintptr_t)fn_ptr;
    memcpy(&fn, &addr, sizeof(fn));
    s1_dl_clear_error();
    return fn(eff_ctx);
#endif
}

int64_t s1_zabi_call_backend_v1(int64_t fn_ptr, int64_t req_bytes) {
#if defined(__wasm__)
    (void)fn_ptr;
    (void)req_bytes;
    s1_dl_set_error("s1_zabi_call_backend_v1 unsupported on wasm");
    return (int64_t)(uintptr_t)g_empty_str_ptr;
#else
    if (fn_ptr == 0) {
        s1_dl_set_error("s1_zabi_call_backend_v1: null function pointer");
        return (int64_t)(uintptr_t)g_empty_str_ptr;
    }
    const S1Str *req = s1_as_str(req_bytes);
    int64_t ctx_ptr = s1_rt_context_ptr();
    S1ZabiBackendV1Fn fn = NULL;
    uintptr_t addr = (uintptr_t)fn_ptr;
    memcpy(&fn, &addr, sizeof(fn));
    s1_dl_clear_error();
    int64_t res_ptr = fn(ctx_ptr, (int64_t)(uintptr_t)req);
    if (res_ptr == 0) return (int64_t)(uintptr_t)g_empty_str_ptr;
    s1_strict_check_kind(res_ptr, S1_KIND_STR, "s1_zabi_call_backend_v1");
    return res_ptr;
#endif
}

int64_t s1_mprotect_ro(int64_t addr, int64_t len) {
#if defined(__wasm__)
    (void)addr;
    (void)len;
    s1_dl_set_error("s1_mprotect_ro unsupported on wasm");
    return -1;
#else
    if (addr == 0 || len <= 0) {
        s1_dl_set_error("s1_mprotect_ro: invalid address or length");
        return -1;
    }
    uintptr_t uaddr = (uintptr_t)addr;
    uintptr_t ulen = (uintptr_t)len;
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    uintptr_t ps = si.dwPageSize != 0u ? (uintptr_t)si.dwPageSize : (uintptr_t)4096u;
#else
    long ps_raw = sysconf(_SC_PAGESIZE);
    uintptr_t ps = (ps_raw > 0) ? (uintptr_t)ps_raw : (uintptr_t)4096u;
#endif
    if (ps == 0u || (ps & (ps - 1u)) != 0u) ps = (uintptr_t)4096u;
    if ((uaddr & (ps - 1u)) != 0u || (ulen & (ps - 1u)) != 0u) {
        s1_dl_set_error("s1_mprotect_ro: address and length must be page-aligned");
        return -1;
    }
    uintptr_t start = uaddr;
    uintptr_t aligned_len = ulen;
#if defined(_WIN32)
    DWORD old_prot = 0;
    if (!VirtualProtect((LPVOID)start, (SIZE_T)aligned_len, PAGE_READONLY, &old_prot)) {
        s1_dl_set_win32_error(GetLastError());
        return -1;
    }
    s1_dl_clear_error();
    return 0;
#else
    if (mprotect((void *)start, (size_t)aligned_len, PROT_READ) != 0) {
        s1_dl_set_error(strerror(errno));
        return -1;
    }
    s1_dl_clear_error();
    return 0;
#endif
#endif
}
