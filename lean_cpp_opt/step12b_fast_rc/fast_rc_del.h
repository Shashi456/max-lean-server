/*
Copyright (c) 2026 Lean Server Optimization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Single-threaded LIFO fast path for lean_dec_ref_cold (LEAN_MIMALLOC && !LEAN_LAZY_RC).
Delegates MT (m_rc < 0), exotic tags, stack overflows, and non-mimalloc/lazy-RC builds to stock_cold.
External finalizers follow Lean's C ABI and must not throw; sibling teardown order is unspecified.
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
#  define LEAN_FRC_LIKELY(x)     __builtin_expect(!!(x), 1)
#  define LEAN_FRC_UNLIKELY(x)   __builtin_expect(!!(x), 0)
#  define LEAN_FRC_INLINE        __attribute__((always_inline)) inline
#  define LEAN_FRC_NOINLINE_COLD __attribute__((noinline, cold))
#  define LEAN_FRC_PREFETCH_R(p) __builtin_prefetch((p), 0, 1)
#else
#  define LEAN_FRC_LIKELY(x)     (x)
#  define LEAN_FRC_UNLIKELY(x)   (x)
#  define LEAN_FRC_INLINE        inline
#  define LEAN_FRC_NOINLINE_COLD
#  define LEAN_FRC_PREFETCH_R(p) ((void)(p))
#endif

namespace lean {
namespace fast_rc {

constexpr unsigned kStackCap = 256;

LEAN_FRC_INLINE int load_rc_relaxed(lean_object * o) noexcept {
#if defined(__GNUC__) || defined(__clang__)
    return __atomic_load_n(&o->m_rc, __ATOMIC_RELAXED);
#else
    return lean_internal_get_rc(o);
#endif
}

template <typename FreeSmallFn, typename FreeBigFn, typename StockColdFn>
LEAN_FRC_INLINE void dec_child_st_or_delegate(
    lean_object * c,
    lean_object ** stk,
    unsigned & sp,
    FreeSmallFn && free_small,
    FreeBigFn && free_big,
    StockColdFn && stock_cold) noexcept {
    if (lean_is_scalar(c)) return;
    int rc = load_rc_relaxed(c);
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
            stock_cold(c); // m_rc == 1 untouched
        }
    } else if (LEAN_FRC_UNLIKELY(rc < 0)) {
        stock_cold(c); // MT child delegated untouched
    }
    // rc == 0: persistent object -> no-op
}

template <typename FreeSmallFn, typename FreeBigFn, typename StockColdFn>
void dec_ref_cold_fast(
    lean_object * o,
    FreeSmallFn && free_small,
    FreeBigFn && free_big,
    StockColdFn && stock_cold) noexcept {
#if defined(LEAN_LAZY_RC) || !defined(LEAN_MIMALLOC)
    (void)free_small;
    (void)free_big;
    stock_cold(o);
#else
    int rc = load_rc_relaxed(o);
    if (LEAN_FRC_UNLIKELY(rc != 1)) {
        // Guard rc < 0 explicitly: stock lean_dec_ref_cold runs atomic fetch_add(+1) whenever rc != 1.
        if (LEAN_FRC_LIKELY(rc < 0)) stock_cold(o);
        else if (rc > 1) lean_internal_sub_rc(o, 1);
        return;
    }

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
        stock_cold(o);
        return;
    }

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
            if (sp > 0) LEAN_FRC_PREFETCH_R(stk[sp - 1]);
            free_small(o);
        } else if (tag == LeanArray) {
            size_t sz = lean_array_size(o);
            lean_object ** data = lean_array_cptr(o);
            for (size_t i = 0; i < sz; ++i) {
                dec_child_st_or_delegate(data[i], stk, sp, free_small, free_big, stock_cold);
            }
            if (sp > 0) LEAN_FRC_PREFETCH_R(stk[sp - 1]);
            free_big(o);
        } else if (tag == LeanClosure) {
            unsigned nf = lean_closure_num_fixed(o);
            lean_object ** args = lean_closure_arg_cptr(o);
            for (unsigned i = 0; i < nf; ++i) {
                dec_child_st_or_delegate(args[i], stk, sp, free_small, free_big, stock_cold);
            }
            if (sp > 0) LEAN_FRC_PREFETCH_R(stk[sp - 1]);
            free_small(o);
        } else {
            stock_cold(o);
        }

        if (sp == 0) return;
        o = stk[--sp];
    }
#endif
}

} // namespace fast_rc
} // namespace lean
