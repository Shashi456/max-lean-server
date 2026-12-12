#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>

extern void lean_rl_call_reset_heartbeat(void);

LEAN_EXPORT lean_obj_res lean_rl_reset_kernel_heartbeat(void) {
    lean_rl_call_reset_heartbeat();
    return lean_box(0);
}

static int is_valid_utf8(const unsigned char *s, size_t n) {
    size_t i = 0;
    while (i < n) {
        unsigned char c = s[i];
        if (c < 0x80) {
            i += 1;
        } else if ((c & 0xE0) == 0xC0) {
            if (i + 1 >= n || (s[i + 1] & 0xC0) != 0x80 || c < 0xC2) return 0;
            i += 2;
        } else if ((c & 0xF0) == 0xE0) {
            if (i + 2 >= n || (s[i + 1] & 0xC0) != 0x80 || (s[i + 2] & 0xC0) != 0x80) return 0;
            if (c == 0xE0 && s[i + 1] < 0xA0) return 0;
            if (c == 0xED && s[i + 1] >= 0xA0) return 0;
            i += 3;
        } else if ((c & 0xF8) == 0xF0) {
            if (i + 3 >= n || (s[i + 1] & 0xC0) != 0x80 || (s[i + 2] & 0xC0) != 0x80 ||
                (s[i + 3] & 0xC0) != 0x80) return 0;
            if (c == 0xF0 && s[i + 1] < 0x90) return 0;
            if (c > 0xF4 || (c == 0xF4 && s[i + 1] >= 0x90)) return 0;
            i += 4;
        } else {
            return 0;
        }
    }
    return 1;
}

LEAN_EXPORT lean_obj_res lean_rl_read_stdin_line_bounded(size_t max_bytes) {
    size_t cap = 4096;
    if (cap > max_bytes + 2) cap = max_bytes + 2;
    if (cap < 16) cap = 16;
    char *buf = (char *)malloc(cap);
    if (!buf) {
        return lean_io_result_mk_ok(lean_mk_string("L"));
    }
    buf[0] = 'O';
    size_t len = 1;
    int oversized = 0;
    int invalid = 0;
    int saw_any = 0;
    int saw_newline = 0;

    flockfile(stdin);
    for (;;) {
        int ch = getc_unlocked(stdin);
        if (ch == EOF) break;
        saw_any = 1;
        if (ch == '\n') {
            saw_newline = 1;
            break;
        }
        if (ch == '\0') {
            invalid = 1;
            continue;
        }
        if (!oversized && !invalid) {
            if (len - 1 >= max_bytes) {
                oversized = 1;
            } else {
                if (len + 2 > cap) {
                    size_t next_cap = cap * 2;
                    if (next_cap > max_bytes + 2) next_cap = max_bytes + 2;
                    char *nb = (char *)realloc(buf, next_cap);
                    if (!nb) {
                        oversized = 1;
                        continue;
                    }
                    buf = nb;
                    cap = next_cap;
                }
                buf[len++] = (char)ch;
            }
        }
    }
    funlockfile(stdin);

    if (!saw_any) {
        free(buf);
        return lean_io_result_mk_ok(lean_mk_string("E"));
    }
    if (oversized) {
        free(buf);
        return lean_io_result_mk_ok(lean_mk_string("L"));
    }
    if (!saw_newline) {
        free(buf);
        return lean_io_result_mk_ok(lean_mk_string("T"));
    }
    if (invalid || !is_valid_utf8((const unsigned char *)(buf + 1), len - 1)) {
        free(buf);
        return lean_io_result_mk_ok(lean_mk_string("U"));
    }
    buf[len] = '\0';
    lean_obj_res out = lean_mk_string(buf);
    free(buf);
    return lean_io_result_mk_ok(out);
}
