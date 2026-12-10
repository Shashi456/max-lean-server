/*
Copyright (c) 2026 Lean Server Optimization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Step 12b (opt-in): 100% C-ABI-compatible single-threaded fast path for
`lean_dec_ref_cold` (`src/runtime/object.cpp`):
  - Guarded by `#if defined(LEAN_LAZY_RC) || !defined(LEAN_MIMALLOC)` so lazy-RC and
    non-mimalloc builds delegate cleanly to unmodified stock `lean_dec_ref_cold_stock`.
  - Non-ST root guard (`rc != 1`): delegates `rc < 0` (MT) to unmodified stock,
    subtracts 1 on `rc > 1`, and leaves persistent `rc == 0` untouched.
  - Single-threaded (`m_rc == 1`) 0-child leaf ctors, Strings, and ScalarArrays
    free immediately (both at root AND inline for dying leaf children, preventing
    stack stranding on `List String` / `Name.str` / `List Expr.bvar` spines!).
  - Iterative L1-hot stack-local LIFO `stk[256]` (2 KiB) handles ST Ctors,
    Arrays, Closures, Strings, and ScalarArrays with zero intrusive 48-bit header
    writes, zero out-of-line `lean_del_core_other` calls, and read-only prefetch
    of `stk[sp - 1]` overlapped with `mi_free(o)`.
  - Multi-threaded (`m_rc < 0`) children, exotic tags (MPZ, Thunk, Task, Promise,
    Ref, External, StructArray), and rare `stk[256]` overflows delegate directly
    with untouched `m_rc` to `LEAN_FRC_NOINLINE_COLD` stock `lean_dec_ref_cold_stock`.
*/
#pragma once

#include <cstddef>
#include <cstdint>

#if defined(__has_include)
#  if __has_include(<lean/lean.h>)
#    include <lean/lean.h>
#  endif
#endif

#if defined(__GNUC__) || defined(__clang__)
#  define LEAN_FRC_LIKELY(x)       __builtin_expect(!!(x), 1)
#  define LEAN_FRC_UNLIKELY(x)     __builtin_expect(!!(x), 0)
#  define LEAN_FRC_INLINE          __attribute__((always_inline)) inline
#  define LEAN_FRC_NOINLINE_COLD   __attribute__((noinline, cold))
#  define LEAN_FRC_PREFETCH_R(p)   __builtin_prefetch((p), 0, 1)
#else
#  define LEAN_FRC_LIKELY(x)       (x)
#  define LEAN_FRC_UNLIKELY(x)     (x)
#  define LEAN_FRC_INLINE          inline
#  define LEAN_FRC_NOINLINE_COLD
#  define LEAN_FRC_PREFETCH_R(p)   ((void)(p))
#endif

namespace lean {
namespace fast_rc {

constexpr unsigned kStackCap = 256;

// Decrement child `c` during ST teardown (omits `noexcept` to match lean_dec_ref_cold
// and lean_external_finalize_proc C++ exception-unwinding semantics):
//   - scalar or persistent (`m_rc == 0`): no-op
//   - ST shared (`m_rc > 1`): subtract 1 in place
//   - ST dying (`m_rc == 1`):
//       * 0-child leaf ctor / String / ScalarArray: free immediately inline (0 stack slots used!)
//       * otherwise push onto L1-hot `stk[256]` (or delegate untouched to `stock_cold` on overflow)
//   - MT (`m_rc < 0`): delegate untouched to unmodified `stock_cold`
template <typename FreeSmallFn, typename FreeBigFn, typename StockColdFn>
LEAN_FRC_INLINE void dec_child_st_or_delegate(
    lean_object * c,
    lean_object ** stk,
    unsigned & sp,
    FreeSmallFn && free_small,
    FreeBigFn && free_big,
    StockColdFn && stock_cold) {
    if (lean_is_scalar(c)) {
        return;
    }
    int rc = lean_internal_get_rc(c);
    if (LEAN_FRC_LIKELY(rc > 1)) {
        lean_internal_sub_rc(c, 1);
    } else if (LEAN_FRC_LIKELY(rc == 1)) {
        uint8_t ctag = static_cast<uint8_t>(lean_ptr_tag(c));
        if (LEAN_FRC_LIKELY(ctag <= LeanMaxCtorTag)) {
            if (lean_ctor_num_objs(c) == 0) {
                free_small(c);
                return;
            }
        } else if (ctag == LeanString || ctag == LeanScalarArray) {
            free_big(c);
            return;
        }
        if (LEAN_FRC_LIKELY(sp < kStackCap)) {
            stk[sp++] = c;
        } else {
            // `c->m_rc` is still 1 (untouched): stock_cold deletes `c` iteratively.
            stock_cold(c);
        }
    } else if (LEAN_FRC_UNLIKELY(rc < 0)) {
        // MT child: delegate untouched to unmodified stock_cold.
        stock_cold(c);
    }
    // rc == 0: persistent / compact-region object -> no-op.
}

template <typename FreeSmallFn, typename FreeBigFn, typename StockColdFn>
void dec_ref_cold_fast(
    lean_object * o,
    FreeSmallFn && free_small,
    FreeBigFn && free_big,
    StockColdFn && stock_cold) {
#if defined(LEAN_LAZY_RC) || !defined(LEAN_MIMALLOC)
    (void)free_small;
    (void)free_big;
    stock_cold(o);
    return;
#else
    int rc = lean_internal_get_rc(o);
    if (LEAN_FRC_UNLIKELY(rc != 1)) {
        // Real upstream `lean_dec_ref_cold` assumes `rc == 1` or `rc < 0` and
        // unconditionally runs atomic `fetch_add(+1)` when `rc != 1`.
        // Guard `rc < 0` explicitly so persistent `rc == 0` is never corrupted
        // and direct calls with `rc > 1` decrement cleanly.
        if (LEAN_FRC_LIKELY(rc < 0)) {
            stock_cold(o);
        } else if (rc > 1) {
            lean_internal_sub_rc(o, 1);
        }
        return;
    }

    // Fast Path 0: 0-child leaf constructor / String / ScalarArray (zero stack setup).
    uint8_t root_tag = static_cast<uint8_t>(lean_ptr_tag(o));
    if (LEAN_FRC_LIKELY(root_tag <= LeanMaxCtorTag)) {
        if (lean_ctor_num_objs(o) == 0) {
            free_small(o);
            return;
        }
    } else if (root_tag == LeanString || root_tag == LeanScalarArray) {
        free_big(o);
        return;
    } else if (root_tag != LeanArray && root_tag != LeanClosure) {
        // Exotic tag with `m_rc == 1` untouched: delegate directly to stock_cold.
        stock_cold(o);
        return;
    }

    // Tight iterative L1-hot stack-local LIFO deletion loop (zero intrusive header writes).
    lean_object * stk[kStackCap];
    unsigned sp = 0;

    while (true) {
        uint8_t tag = static_cast<uint8_t>(lean_ptr_tag(o));

        if (LEAN_FRC_LIKELY(tag <= LeanMaxCtorTag)) {
            unsigned n = lean_ctor_num_objs(o);
            lean_object ** objs = lean_ctor_obj_cptr(o);
            for (unsigned i = 0; i < n; ++i) {
                dec_child_st_or_delegate(objs[i], stk, sp, free_small, free_big, stock_cold);
            }
            if (sp > 0) {
                LEAN_FRC_PREFETCH_R(stk[sp - 1]);
            }
            free_small(o);
        } else if (tag == LeanArray) {
            size_t sz = lean_array_size(o);
            lean_object ** data = lean_array_cptr(o);
            for (size_t i = 0; i < sz; ++i) {
                dec_child_st_or_delegate(data[i], stk, sp, free_small, free_big, stock_cold);
            }
            if (sp > 0) {
                LEAN_FRC_PREFETCH_R(stk[sp - 1]);
            }
            free_big(o);
        } else if (tag == LeanClosure) {
            unsigned nf = lean_closure_num_fixed(o);
            lean_object ** args = lean_closure_arg_cptr(o);
            for (unsigned i = 0; i < nf; ++i) {
                dec_child_st_or_delegate(args[i], stk, sp, free_small, free_big, stock_cold);
            }
            if (sp > 0) {
                LEAN_FRC_PREFETCH_R(stk[sp - 1]);
            }
            // Under LEAN_MIMALLOC (guarded above), free_small calls inline mi_free(o),
            // avoiding out-of-line lean_free_object tag dispatch (Carbon P2-1).
            free_small(o);
        } else {
            // Exotic tag: `o` entered from ST path so `o->m_rc == 1` is untouched.
            stock_cold(o);
        }

        if (sp == 0) {
            return;
        }
        o = stk[--sp];
    }
#endif
}

} // namespace fast_rc
} // namespace lean
