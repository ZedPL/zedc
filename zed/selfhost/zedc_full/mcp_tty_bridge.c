/*
 * Standalone POSIX/Windows raw-mode TTY bridge for pure-Zed interactive MCP setup TUI.
 *
 * Compiled and linked alongside `zed/selfhost/stage1_driver/rt_shim.c` (`-O2 -Wall -Wextra -Werror`)
 * by `scripts/build_pure_zed_release.sh`. Zero external dependencies beyond libc / Win32 kernel32.
 */

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static int g_zed_bpaste_active = 0;

int64_t s1_tty_set_bracketed_paste(int64_t enable);

#if defined(_WIN32)
#include <io.h>
#include <windows.h>

#ifndef ENABLE_VIRTUAL_TERMINAL_INPUT
#define ENABLE_VIRTUAL_TERMINAL_INPUT 0x0200
#endif

static DWORD g_zed_saved_in_mode = 0;
static int g_zed_raw_active = 0;
static int g_zed_atexit_registered = 0;

int64_t s1_tty_leave_raw(void);

static void zed_tty_atexit_restore(void) {
    if (g_zed_bpaste_active) {
        (void)s1_tty_set_bracketed_paste(0);
    }
    (void)s1_tty_leave_raw();
}

int64_t s1_tty_is_tty(void) {
    return (_isatty(0) && _isatty(2)) ? 1 : 0;
}

int64_t s1_tty_enter_raw(void) {
    if (!s1_tty_is_tty()) {
        return -1;
    }
    if (g_zed_raw_active) {
        return 0;
    }
    HANDLE hin = GetStdHandle(STD_INPUT_HANDLE);
    DWORD mode = 0;
    if (hin == INVALID_HANDLE_VALUE || !GetConsoleMode(hin, &mode)) {
        return -1;
    }
    g_zed_saved_in_mode = mode;
    DWORD raw = mode & ~(DWORD)(ENABLE_ECHO_INPUT | ENABLE_LINE_INPUT | ENABLE_PROCESSED_INPUT);
    raw |= ENABLE_VIRTUAL_TERMINAL_INPUT;
    if (!SetConsoleMode(hin, raw)) {
        return -1;
    }
    g_zed_raw_active = 1;
    if (!g_zed_atexit_registered) {
        g_zed_atexit_registered = 1;
        (void)atexit(zed_tty_atexit_restore);
    }
    return 0;
}

int64_t s1_tty_leave_raw(void) {
    if (!g_zed_raw_active) {
        return 0;
    }
    HANDLE hin = GetStdHandle(STD_INPUT_HANDLE);
    g_zed_raw_active = 0;
    if (hin == INVALID_HANDLE_VALUE) {
        return -1;
    }
    return SetConsoleMode(hin, g_zed_saved_in_mode) ? 0 : -1;
}

struct zed_win_pollfd {
    int fd;
    short events;
    short revents;
};

int poll(void *fds_ptr, unsigned long long nfds, int timeout_ms) {
    struct zed_win_pollfd *fds = (struct zed_win_pollfd *)fds_ptr;
    if (fds == NULL || nfds == 0) {
        return 0;
    }
    fds[0].revents = 0;
    if (fds[0].fd != 0) {
        return -1;
    }
    HANDLE hin = GetStdHandle(STD_INPUT_HANDLE);
    if (hin == INVALID_HANDLE_VALUE || hin == NULL) {
        return -1;
    }
    DWORD wait_ms = timeout_ms < 0 ? INFINITE : (DWORD)timeout_ms;
    DWORD w = WaitForSingleObject(hin, wait_ms);
    if (w == WAIT_OBJECT_0) {
        fds[0].revents = fds[0].events;
        return 1;
    }
    if (w == WAIT_TIMEOUT) {
        return 0;
    }
    return -1;
}

int64_t s1_tty_read_byte(void) {
    HANDLE hin = GetStdHandle(STD_INPUT_HANDLE);
    unsigned char ch = 0;
    DWORD nread = 0;
    if (hin == INVALID_HANDLE_VALUE || !ReadFile(hin, &ch, 1, &nread, NULL) || nread != 1) {
        return -1;
    }
    return (int64_t)ch;
}

int64_t s1_tty_rows(void) {
    if (!s1_tty_is_tty()) {
        return 24;
    }
    HANDLE herr = GetStdHandle(STD_ERROR_HANDLE);
    CONSOLE_SCREEN_BUFFER_INFO info;
    if (herr != INVALID_HANDLE_VALUE && GetConsoleScreenBufferInfo(herr, &info)) {
        int rows = (int)(info.srWindow.Bottom - info.srWindow.Top + 1);
        if (rows > 0) {
            return (int64_t)rows;
        }
    }
    return 24;
}

int64_t s1_tty_cols(void) {
    if (!s1_tty_is_tty()) {
        return 80;
    }
    HANDLE hout = GetStdHandle(STD_OUTPUT_HANDLE);
    CONSOLE_SCREEN_BUFFER_INFO info;
    if (hout != INVALID_HANDLE_VALUE && GetConsoleScreenBufferInfo(hout, &info)) {
        int cols = (int)(info.srWindow.Right - info.srWindow.Left + 1);
        if (cols > 0) {
            return (int64_t)cols;
        }
    }
    HANDLE herr = GetStdHandle(STD_ERROR_HANDLE);
    if (herr != INVALID_HANDLE_VALUE && GetConsoleScreenBufferInfo(herr, &info)) {
        int cols = (int)(info.srWindow.Right - info.srWindow.Left + 1);
        if (cols > 0) {
            return (int64_t)cols;
        }
    }
    return 80;
}

int64_t s1_tty_write_stdout(const char *buf, int64_t len) {
    if (buf == NULL || len <= 0) {
        return 0;
    }
    HANDLE hout = GetStdHandle(STD_OUTPUT_HANDLE);
    if (hout == INVALID_HANDLE_VALUE) {
        return -1;
    }
    int64_t off = 0;
    while (off < len) {
        int64_t rem = len - off;
        DWORD chunk = rem > 0x7FFF0000 ? (DWORD)0x7FFF0000 : (DWORD)rem;
        DWORD written = 0;
        if (!WriteFile(hout, buf + off, chunk, &written, NULL)) {
            return -1;
        }
        if (written == 0) {
            break;
        }
        off += (int64_t)written;
    }
    return off;
}

int64_t s1_tty_write_stderr(const char *buf, int64_t len) {
    if (buf == NULL || len <= 0) {
        return 0;
    }
    HANDLE herr = GetStdHandle(STD_ERROR_HANDLE);
    if (herr == INVALID_HANDLE_VALUE) {
        return -1;
    }
    int64_t off = 0;
    while (off < len) {
        int64_t rem = len - off;
        DWORD chunk = rem > 0x7FFF0000 ? (DWORD)0x7FFF0000 : (DWORD)rem;
        DWORD written = 0;
        if (!WriteFile(herr, buf + off, chunk, &written, NULL)) {
            return -1;
        }
        if (written == 0) {
            break;
        }
        off += (int64_t)written;
    }
    return off;
}

#else

#include <errno.h>
#include <sys/ioctl.h>
#include <termios.h>
#include <unistd.h>

static struct termios g_zed_saved_termios;
static int g_zed_raw_active = 0;
static int g_zed_atexit_registered = 0;

int64_t s1_tty_leave_raw(void);

static void zed_tty_atexit_restore(void) {
    if (g_zed_bpaste_active) {
        (void)s1_tty_set_bracketed_paste(0);
    }
    (void)s1_tty_leave_raw();
}

int64_t s1_tty_is_tty(void) {
    return (isatty(STDIN_FILENO) && isatty(STDERR_FILENO)) ? 1 : 0;
}

int64_t s1_tty_enter_raw(void) {
    if (!s1_tty_is_tty()) {
        return -1;
    }
    if (g_zed_raw_active) {
        return 0;
    }
    if (tcgetattr(STDIN_FILENO, &g_zed_saved_termios) != 0) {
        return -1;
    }
    struct termios raw = g_zed_saved_termios;
    raw.c_lflag &= ~(tcflag_t)(ICANON | ECHO | ISIG);
    raw.c_iflag &= ~(tcflag_t)(IXON | ICRNL);
    raw.c_cc[VMIN] = 1;
    raw.c_cc[VTIME] = 0;
    for (;;) {
        if (tcsetattr(STDIN_FILENO, TCSANOW, &raw) == 0) {
            break;
        }
        if (errno == EINTR) {
            continue;
        }
        return -1;
    }
    g_zed_raw_active = 1;
    if (!g_zed_atexit_registered) {
        g_zed_atexit_registered = 1;
        (void)atexit(zed_tty_atexit_restore);
    }
    return 0;
}

int64_t s1_tty_leave_raw(void) {
    if (!g_zed_raw_active) {
        return 0;
    }
    g_zed_raw_active = 0;
    for (;;) {
        if (tcsetattr(STDIN_FILENO, TCSANOW, &g_zed_saved_termios) == 0) {
            return 0;
        }
        if (errno == EINTR) {
            continue;
        }
        return -1;
    }
}

int64_t s1_tty_read_byte(void) {
    unsigned char ch = 0;
    for (;;) {
        ssize_t n = read(STDIN_FILENO, &ch, 1);
        if (n == 1) {
            return (int64_t)ch;
        }
        if (n < 0 && errno == EINTR) {
            continue;
        }
        return -1;
    }
}

int64_t s1_tty_rows(void) {
    if (!s1_tty_is_tty()) {
        return 24;
    }
    struct winsize ws;
    for (;;) {
        if (ioctl(STDERR_FILENO, TIOCGWINSZ, &ws) == 0) {
            if (ws.ws_row > 0) {
                return (int64_t)ws.ws_row;
            }
            return 24;
        }
        if (errno == EINTR) {
            continue;
        }
        return 24;
    }
}

int64_t s1_tty_cols(void) {
    if (!s1_tty_is_tty()) {
        return 80;
    }
    struct winsize ws;
    for (;;) {
        if (ioctl(STDOUT_FILENO, TIOCGWINSZ, &ws) == 0) {
            if (ws.ws_col > 0) {
                return (int64_t)ws.ws_col;
            }
            break;
        }
        if (errno == EINTR) {
            continue;
        }
        break;
    }
    for (;;) {
        if (ioctl(STDERR_FILENO, TIOCGWINSZ, &ws) == 0) {
            if (ws.ws_col > 0) {
                return (int64_t)ws.ws_col;
            }
            return 80;
        }
        if (errno == EINTR) {
            continue;
        }
        return 80;
    }
}

int64_t s1_tty_write_stdout(const char *buf, int64_t len) {
    if (buf == NULL || len <= 0) {
        return 0;
    }
    int64_t off = 0;
    while (off < len) {
        ssize_t n = write(STDOUT_FILENO, buf + off, (size_t)(len - off));
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            return -1;
        }
        if (n == 0) {
            break;
        }
        off += (int64_t)n;
    }
    return off;
}

int64_t s1_tty_write_stderr(const char *buf, int64_t len) {
    if (buf == NULL || len <= 0) {
        return 0;
    }
    int64_t off = 0;
    while (off < len) {
        ssize_t n = write(STDERR_FILENO, buf + off, (size_t)(len - off));
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            return -1;
        }
        if (n == 0) {
            break;
        }
        off += (int64_t)n;
    }
    return off;
}

#endif

int64_t s1_tty_no_color(void) {
    const char *nc = getenv("NO_COLOR");
    if (nc != NULL && nc[0] != '\0') {
        return 1;
    }
    const char *term = getenv("TERM");
    if (term != NULL && strcmp(term, "dumb") == 0) {
        return 1;
    }
    return 0;
}

int64_t s1_tty_set_bracketed_paste(int64_t enable) {
    if (!s1_tty_is_tty()) {
        g_zed_bpaste_active = 0;
        return 0;
    }
    if (enable != 0) {
        if (g_zed_bpaste_active) {
            return 0;
        }
        static const char k_on[] = "\x1b[?2004h";
        g_zed_bpaste_active = 1;
        return s1_tty_write_stdout(k_on, 8) == 8 ? 0 : -1;
    }
    if (!g_zed_bpaste_active) {
        return 0;
    }
    static const char k_off[] = "\x1b[?2004l";
    g_zed_bpaste_active = 0;
    return s1_tty_write_stdout(k_off, 8) == 8 ? 0 : -1;
}
