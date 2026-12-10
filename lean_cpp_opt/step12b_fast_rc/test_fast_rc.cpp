#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <thread>
#include <vector>

// Exact Lean v4.34.0-rc1 object header & tag definitions (from include/lean/lean.h:92-328).
#define LeanMaxCtorTag  243
#define LeanPromise     244
#define LeanClosure     245
#define LeanArray       246
#define LeanStructArray 247
#define LeanScalarArray 248
#define LeanString      249
#define LeanMPZ         250
#define LeanThunk       251
#define LeanTask        252
#define LeanRef         253
#define LeanExternal    254

struct lean_object {
    int      m_rc;
    unsigned m_cs_sz : 16;
    unsigned m_other : 8;
    unsigned m_tag   : 8;
};

struct lean_ctor_object {
    lean_object   m_header;
    lean_object * m_objs[];
};

struct lean_array_object {
    lean_object   m_header;
    size_t        m_size;
    size_t        m_capacity;
    lean_object * m_data[];
};

struct lean_sarray_object {
    lean_object m_header;
    size_t      m_size;
    size_t      m_capacity;
    uint8_t     m_data[];
};

struct lean_string_object {
    lean_object m_header;
    size_t      m_size;
    size_t      m_capacity;
    size_t      m_length;
    char        m_data[];
};

struct lean_closure_object {
    lean_object   m_header;
    void *        m_fun;
    uint16_t      m_arity;
    uint16_t      m_num_fixed;
    lean_object * m_objs[];
};

struct lean_ref_object {
    lean_object   m_header;
    lean_object * m_value;
};

struct lean_external_class {
    void (*m_finalize)(void *);
};

struct lean_external_object {
    lean_object           m_header;
    lean_external_class * m_class;
    void *                m_data;
};

static inline bool lean_is_scalar(lean_object * o) { return ((size_t)(o) & 1u) == 1u; }
static inline lean_object * lean_box(size_t n) { return (lean_object *)(((size_t)(n) << 1) | 1u); }
static inline uint8_t lean_ptr_tag(lean_object * o) { return static_cast<uint8_t>(o->m_tag); }
static inline unsigned lean_ctor_num_objs(lean_object * o) { return o->m_other; }
static inline lean_object ** lean_ctor_obj_cptr(lean_object * o) { return reinterpret_cast<lean_ctor_object *>(o)->m_objs; }
static inline size_t lean_array_size(lean_object * o) { return reinterpret_cast<lean_array_object *>(o)->m_size; }
static inline lean_object ** lean_array_cptr(lean_object * o) { return reinterpret_cast<lean_array_object *>(o)->m_data; }
static inline unsigned lean_closure_num_fixed(lean_object * o) { return reinterpret_cast<lean_closure_object *>(o)->m_num_fixed; }
static inline lean_object ** lean_closure_arg_cptr(lean_object * o) { return reinterpret_cast<lean_closure_object *>(o)->m_objs; }

static inline int lean_internal_get_rc(lean_object * o) { return o->m_rc; }
static inline void lean_internal_sub_rc(lean_object * o, int sub) { o->m_rc -= sub; }
static inline std::atomic<int> * lean_get_rc_mt_addr(lean_object * o) {
    return reinterpret_cast<std::atomic<int> *>(&o->m_rc);
}

// Define LEAN_MIMALLOC by default so the test suite exercises the ST fast path;
// pass -DLEAN_FAST_RC_TEST_NO_MIMALLOC to verify the !defined(LEAN_MIMALLOC) fallback guard.
#ifndef LEAN_FAST_RC_TEST_NO_MIMALLOC
#  ifndef LEAN_MIMALLOC
#    define LEAN_MIMALLOC 1
#  endif
#endif

#include "fast_rc_del.h"

namespace {

std::atomic<int64_t> g_live_small{0};
std::atomic<int64_t> g_live_big{0};
std::atomic<int64_t> g_stock_overflow_calls{0};
std::atomic<int64_t> g_external_finalized{0};
std::atomic<int64_t> g_mt_exotic_rc_was_zero{0};

void require(bool cond, char const * msg, int line) {
    if (!cond) {
        std::fprintf(stderr, "FAIL line %d: %s\n", line, msg);
        std::abort();
    }
}
#define CHECK(cond) require((cond), #cond, __LINE__)

lean_object * alloc_ctor(unsigned tag, unsigned num_objs, int rc = 1) {
    size_t sz = sizeof(lean_ctor_object) + sizeof(lean_object *) * num_objs;
    auto * o = static_cast<lean_ctor_object *>(std::malloc(sz));
    CHECK(o != nullptr);
    o->m_header.m_rc = rc;
    o->m_header.m_cs_sz = static_cast<unsigned>(sz & 0xFFFFu);
    o->m_header.m_other = num_objs;
    o->m_header.m_tag = tag;
    for (unsigned i = 0; i < num_objs; ++i) {
        o->m_objs[i] = lean_box(i);
    }
    if (rc != 0) g_live_small.fetch_add(1, std::memory_order_relaxed);
    return &o->m_header;
}

lean_object * alloc_array(size_t n, int rc = 1) {
    size_t sz = sizeof(lean_array_object) + sizeof(lean_object *) * n;
    auto * o = static_cast<lean_array_object *>(std::malloc(sz));
    CHECK(o != nullptr);
    o->m_header.m_rc = rc;
    o->m_header.m_cs_sz = 0;
    o->m_header.m_other = 0;
    o->m_header.m_tag = LeanArray;
    o->m_size = n;
    o->m_capacity = n;
    for (size_t i = 0; i < n; ++i) {
        o->m_data[i] = lean_box(i);
    }
    if (rc != 0) g_live_big.fetch_add(1, std::memory_order_relaxed);
    return &o->m_header;
}

lean_object * alloc_closure(unsigned nf, int rc = 1) {
    size_t sz = sizeof(lean_closure_object) + sizeof(lean_object *) * nf;
    auto * o = static_cast<lean_closure_object *>(std::malloc(sz));
    CHECK(o != nullptr);
    o->m_header.m_rc = rc;
    o->m_header.m_cs_sz = 0;
    o->m_header.m_other = 0;
    o->m_header.m_tag = LeanClosure;
    o->m_fun = nullptr;
    o->m_arity = static_cast<uint16_t>(nf + 1);
    o->m_num_fixed = static_cast<uint16_t>(nf);
    for (unsigned i = 0; i < nf; ++i) {
        o->m_objs[i] = lean_box(i);
    }
    if (rc != 0) g_live_small.fetch_add(1, std::memory_order_relaxed);
    return &o->m_header;
}

lean_object * alloc_string(size_t len, int rc = 1) {
    size_t sz = sizeof(lean_string_object) + len + 1;
    auto * o = static_cast<lean_string_object *>(std::malloc(sz));
    CHECK(o != nullptr);
    o->m_header.m_rc = rc;
    o->m_header.m_cs_sz = 0;
    o->m_header.m_other = 0;
    o->m_header.m_tag = LeanString;
    o->m_size = len + 1;
    o->m_capacity = len + 1;
    o->m_length = len;
    std::memset(o->m_data, 'a', len);
    o->m_data[len] = '\0';
    if (rc != 0) g_live_big.fetch_add(1, std::memory_order_relaxed);
    return &o->m_header;
}

lean_object * alloc_sarray(size_t len, int rc = 1) {
    size_t sz = sizeof(lean_sarray_object) + len;
    auto * o = static_cast<lean_sarray_object *>(std::malloc(sz));
    CHECK(o != nullptr);
    o->m_header.m_rc = rc;
    o->m_header.m_cs_sz = 0;
    o->m_header.m_other = 1;
    o->m_header.m_tag = LeanScalarArray;
    o->m_size = len;
    o->m_capacity = len;
    if (rc != 0) g_live_big.fetch_add(1, std::memory_order_relaxed);
    return &o->m_header;
}

lean_object * alloc_ref(lean_object * val, int rc = 1) {
    auto * o = static_cast<lean_ref_object *>(std::malloc(sizeof(lean_ref_object)));
    CHECK(o != nullptr);
    o->m_header.m_rc = rc;
    o->m_header.m_cs_sz = static_cast<unsigned>(sizeof(lean_ref_object));
    o->m_header.m_other = 0;
    o->m_header.m_tag = LeanRef;
    o->m_value = val;
    if (rc != 0) g_live_small.fetch_add(1, std::memory_order_relaxed);
    return &o->m_header;
}

lean_object * alloc_external(lean_external_class * cls, void * data, int rc = 1) {
    auto * o = static_cast<lean_external_object *>(std::malloc(sizeof(lean_external_object)));
    CHECK(o != nullptr);
    o->m_header.m_rc = rc;
    o->m_header.m_cs_sz = static_cast<unsigned>(sizeof(lean_external_object));
    o->m_header.m_other = 0;
    o->m_header.m_tag = LeanExternal;
    o->m_class = cls;
    o->m_data = data;
    if (rc != 0) g_live_small.fetch_add(1, std::memory_order_relaxed);
    return &o->m_header;
}

void free_small_tracked(lean_object * o) noexcept {
    // Catch any accidental free of a persistent (m_rc == 0) ST object (note MT dying objects have m_rc == 0).
    CHECK(o->m_tag <= LeanMaxCtorTag || o->m_tag == LeanClosure || o->m_tag == LeanRef || o->m_tag == LeanExternal);
    g_live_small.fetch_sub(1, std::memory_order_relaxed);
    std::free(o);
}

void free_big_tracked(lean_object * o) noexcept {
    CHECK(o->m_tag == LeanArray || o->m_tag == LeanString || o->m_tag == LeanScalarArray);
    g_live_big.fetch_sub(1, std::memory_order_relaxed);
    std::free(o);
}

// Faithful model of stock Lean's intrusive 48-bit `lean_del_core` (object.cpp).
static inline void stock_set_next(lean_object * o, lean_object * next) noexcept {
    uintptr_t v = reinterpret_cast<uintptr_t>(next);
    o->m_rc = static_cast<int>(static_cast<uint32_t>(v & 0xFFFFFFFFULL));
    o->m_cs_sz = static_cast<unsigned>((v >> 32) & 0xFFFFULL);
}

static inline lean_object * stock_get_next(lean_object * o) noexcept {
    uintptr_t lo = static_cast<uint32_t>(o->m_rc);
    uintptr_t hi = static_cast<uint64_t>(o->m_cs_sz) << 32;
    return reinterpret_cast<lean_object *>(lo | hi);
}

static inline void stock_dec_push(lean_object * c, lean_object *& todo) noexcept {
    if (lean_is_scalar(c)) return;
    int rc = lean_internal_get_rc(c);
    if (rc > 1) {
        lean_internal_sub_rc(c, 1);
    } else if (rc == 1) {
        stock_set_next(c, todo);
        todo = c;
    } else if (rc < 0) {
        if (std::atomic_fetch_add_explicit(lean_get_rc_mt_addr(c), 1, std::memory_order_acq_rel) == -1) {
            stock_set_next(c, todo);
            todo = c;
        }
    }
}

__attribute__((noinline)) lean_object * stock_del_core_other(lean_object * o, uint8_t tag, lean_object * todo) noexcept {
    if (tag == LeanArray) {
        size_t sz = lean_array_size(o);
        lean_object ** data = lean_array_cptr(o);
        for (size_t i = 0; i < sz; ++i) {
            stock_dec_push(data[i], todo);
        }
        free_big_tracked(o);
    } else if (tag == LeanClosure) {
        unsigned nf = lean_closure_num_fixed(o);
        lean_object ** args = lean_closure_arg_cptr(o);
        for (unsigned i = 0; i < nf; ++i) {
            stock_dec_push(args[i], todo);
        }
        free_small_tracked(o);
    } else if (tag == LeanString || tag == LeanScalarArray) {
        free_big_tracked(o);
    } else if (tag == LeanRef) {
        if (o->m_rc == 0) {
            g_mt_exotic_rc_was_zero.fetch_add(1, std::memory_order_relaxed);
        }
        stock_dec_push(reinterpret_cast<lean_ref_object *>(o)->m_value, todo);
        free_small_tracked(o);
    } else if (tag == LeanExternal) {
        if (o->m_rc == 0) {
            g_mt_exotic_rc_was_zero.fetch_add(1, std::memory_order_relaxed);
        }
        // Matches pinned object.cpp:421-437 / 0x1064e7c44: invoke finalizer BEFORE freeing object.
        auto * ext = reinterpret_cast<lean_external_object *>(o);
        ext->m_class->m_finalize(ext->m_data);
        free_small_tracked(o);
    } else {
        CHECK(false);
    }
    return todo;
}

void stock_del_core(lean_object * o) noexcept {
    g_stock_overflow_calls.fetch_add(1, std::memory_order_relaxed);
    lean_object * todo = nullptr;
    while (true) {
        uint8_t tag = lean_ptr_tag(o);
        if (tag <= LeanMaxCtorTag) {
            unsigned n = lean_ctor_num_objs(o);
            lean_object ** objs = lean_ctor_obj_cptr(o);
            for (unsigned i = 0; i < n; ++i) {
                stock_dec_push(objs[i], todo);
            }
            free_small_tracked(o);
        } else {
            todo = stock_del_core_other(o, tag, todo);
        }
        if (todo == nullptr) return;
        o = todo;
        todo = stock_get_next(o);
    }
}

// Faithful model of real v4.34.0-rc1 _lean_dec_ref_cold (0x1064de0f4 / object.cpp:444):
// unconditionally executes atomic_fetch_add(+1) whenever m_rc != 1!
// This genuinely tests that dec_ref_cold_fast's `rc < 0` / `rc > 1` / `rc == 0` guard
// protects persistent and ST >1 objects from ever hitting atomic_fetch_add.
void stock_dec_ref_cold(lean_object * o) noexcept {
    if (lean_internal_get_rc(o) == 1) {
        stock_del_core(o);
    } else if (std::atomic_fetch_add_explicit(lean_get_rc_mt_addr(o), 1, std::memory_order_acq_rel) == -1) {
        stock_del_core(o);
    }
}

void fast_dec_ref_cold(lean_object * o) {
    lean::fast_rc::dec_ref_cold_fast(o, free_small_tracked, free_big_tracked, stock_dec_ref_cold);
}

// Faithful model of inline `lean_dec_ref` from include/lean/lean.h:615:
// handles ST rc > 1 inline and only calls cold path on rc == 1 or MT rc < 0.
void dec_ref_model(lean_object * o) {
    if (lean_is_scalar(o)) return;
    int rc = lean_internal_get_rc(o);
    if (rc > 1) {
        lean_internal_sub_rc(o, 1);
    } else if (rc != 0) {
        fast_dec_ref_cold(o);
    }
}

void reset_counters() {
    g_live_small.store(0);
    g_live_big.store(0);
    g_stock_overflow_calls.store(0);
    g_external_finalized.store(0);
    g_mt_exotic_rc_was_zero.store(0);
}

void test_basic_and_persistent() {
    reset_counters();
    // Persistent objects (m_rc == 0) must never be freed even if passed directly to cold path.
    lean_object * p_ctor = alloc_ctor(0, 0, /*rc=*/0);
    lean_object * p_str = alloc_string(8, /*rc=*/0);
#if defined(LEAN_MIMALLOC) && !defined(LEAN_LAZY_RC)
    fast_dec_ref_cold(p_ctor);
    fast_dec_ref_cold(p_str);
    CHECK(p_ctor->m_rc == 0 && p_str->m_rc == 0);

    // ST rc > 1 cold call decrements by 1 without freeing.
    lean_object * shared = alloc_ctor(1, 0, /*rc=*/3);
    fast_dec_ref_cold(shared);
    CHECK(shared->m_rc == 2 && g_live_small.load() == 1);
    fast_dec_ref_cold(shared);
    CHECK(shared->m_rc == 1 && g_live_small.load() == 1);
    fast_dec_ref_cold(shared);
    CHECK(g_live_small.load() == 0);
#endif

    // Leaf ctor, string, sarray, and LeanClosure (free_small) fast paths.
    fast_dec_ref_cold(alloc_ctor(0, 0));
    fast_dec_ref_cold(alloc_string(32));
    fast_dec_ref_cold(alloc_sarray(64));
    lean_object * clos = alloc_closure(2);
    lean_closure_arg_cptr(clos)[0] = alloc_string(16);
    lean_closure_arg_cptr(clos)[1] = alloc_ctor(0, 0);
    fast_dec_ref_cold(clos);
    CHECK(g_live_small.load() == 0 && g_live_big.load() == 0);
#if defined(LEAN_MIMALLOC) && !defined(LEAN_LAZY_RC)
    CHECK(g_stock_overflow_calls.load() == 0);
#else
    // Guard active: every call must delegate cleanly to unmodified stock_dec_ref_cold.
    CHECK(g_stock_overflow_calls.load() == 4);
#endif

    // Duplicate same child in 2-child ctor (rc == 2 -> dec to 1 -> dec to 0 once).
    lean_object * dup = alloc_ctor(2, 0, /*rc=*/2);
    lean_object * pair = alloc_ctor(3, 2);
    lean_ctor_obj_cptr(pair)[0] = dup;
    lean_ctor_obj_cptr(pair)[1] = dup;
    fast_dec_ref_cold(pair);
    CHECK(g_live_small.load() == 0);

    std::free(p_ctor);
    std::free(p_str);
}

void test_deep_spines_and_wide_overflow() {
    reset_counters();
    // 1a. 500,000-node deep 2-child List.cons spine with boxed scalar heads (O(1) stack, 0 overflow).
    lean_object * cur = alloc_ctor(0, 0);
    for (int i = 0; i < 500000; ++i) {
        lean_object * node = alloc_ctor(1, 2);
        lean_ctor_obj_cptr(node)[0] = lean_box(static_cast<size_t>(i));
        lean_ctor_obj_cptr(node)[1] = cur;
        cur = node;
    }
    fast_dec_ref_cold(cur);
    CHECK(g_live_small.load() == 0 && g_live_big.load() == 0);
#if defined(LEAN_MIMALLOC) && !defined(LEAN_LAZY_RC)
    CHECK(g_stock_overflow_calls.load() == 0);
#else
    CHECK(g_stock_overflow_calls.load() > 0);
#endif

    // 1b. 500,000-node deep `List String` spine (Carbon C-3 regression):
    //     Every head is a heap String pushed before tail; inline leaf freeing must
    //     keep sp <= 1 with ZERO stk[256] overflow calls!
    lean_object * scur = alloc_ctor(0, 0);
    for (int i = 0; i < 500000; ++i) {
        lean_object * node = alloc_ctor(1, 2);
        lean_ctor_obj_cptr(node)[0] = (i & 1) ? alloc_string(16) : alloc_ctor(0, 0);
        lean_ctor_obj_cptr(node)[1] = scur;
        scur = node;
    }
    fast_dec_ref_cold(scur);
    CHECK(g_live_small.load() == 0 && g_live_big.load() == 0);
#if defined(LEAN_MIMALLOC) && !defined(LEAN_LAZY_RC)
    CHECK(g_stock_overflow_calls.load() == 0);
#else
    CHECK(g_stock_overflow_calls.load() > 0);
#endif

    // 2. Wide 2,000-element Array overflowing stk[256], testing BOTH:
    //    - `shared_retained` (200 array refs + 1 external ref -> survives at rc == 1)
    //    - `shared_released_at_overflow` (exact 200 array refs, last ref dropped AFTER stk[256] overflow!)
    lean_object * shared_retained = alloc_ctor(5, 0, /*rc=*/201);
    lean_object * shared_released = alloc_ctor(6, 1, /*rc=*/200);
    lean_ctor_obj_cptr(shared_released)[0] = alloc_string(20);
    lean_object * arr = alloc_array(2000);
    for (size_t i = 0; i < 2000; ++i) {
        lean_object * child = alloc_ctor(7, 2);
        lean_ctor_obj_cptr(child)[0] = (i % 10 == 5) ? shared_released : alloc_string(12);
        lean_ctor_obj_cptr(child)[1] = (i % 10 == 0) ? shared_retained : alloc_ctor(8, 0);
        lean_array_cptr(arr)[i] = child;
    }
    fast_dec_ref_cold(arr);
    CHECK(g_stock_overflow_calls.load() > 0);
    CHECK(shared_retained->m_rc == 1);
    fast_dec_ref_cold(shared_retained);
    CHECK(g_live_small.load() == 0 && g_live_big.load() == 0);

    // 3. 100,000-deep alternating LeanRef -> Ctor -> LeanRef chain (O(1) stack across exotic handoff!).
    lean_object * rcur = alloc_ctor(0, 0);
    for (int i = 0; i < 50000; ++i) {
        lean_object * r = alloc_ref(rcur);
        lean_object * c = alloc_ctor(1, 1);
        lean_ctor_obj_cptr(c)[0] = r;
        rcur = c;
    }
    fast_dec_ref_cold(rcur);
    CHECK(g_live_small.load() == 0 && g_live_big.load() == 0);
}

void reentrant_finalize(void * data) {
    g_external_finalized.fetch_add(1, std::memory_order_relaxed);
    if (data != nullptr) {
        fast_dec_ref_cold(static_cast<lean_object *>(data));
    }
}

void test_mixed_dag_and_reentrant_external() {
    reset_counters();
    lean_external_class ext_cls{reentrant_finalize};

    // Build a 15-level complete binary tree (32,767 nodes) + random mixed DAG.
    std::mt19937_64 rng(0x123456789ABCDEFULL);
    std::vector<lean_object *> pool;
    lean_object * persist = alloc_ctor(0, 0, /*rc=*/0);

    for (int i = 0; i < 20000; ++i) {
        int kind = static_cast<int>(rng() % 8);
        lean_object * obj = nullptr;
        if (kind <= 3) {
            unsigned arity = static_cast<unsigned>(rng() % 5);
            obj = alloc_ctor(static_cast<unsigned>(i % 240), arity);
            for (unsigned j = 0; j < arity; ++j) {
                if (!pool.empty() && (rng() % 3) != 0) {
                    size_t idx = rng() % pool.size();
                    lean_object * ch = pool[idx];
                    if (ch->m_rc > 0) ch->m_rc += 1;
                    lean_ctor_obj_cptr(obj)[j] = ch;
                } else if ((rng() % 4) == 0) {
                    lean_ctor_obj_cptr(obj)[j] = persist;
                }
            }
        } else if (kind == 4) {
            size_t n = rng() % 12;
            obj = alloc_array(n);
            for (size_t j = 0; j < n; ++j) {
                if (!pool.empty() && (rng() % 2) == 0) {
                    lean_object * ch = pool[rng() % pool.size()];
                    if (ch->m_rc > 0) ch->m_rc += 1;
                    lean_array_cptr(obj)[j] = ch;
                }
            }
        } else if (kind == 5) {
            unsigned nf = static_cast<unsigned>(rng() % 6);
            obj = alloc_closure(nf);
            for (unsigned j = 0; j < nf; ++j) {
                if (!pool.empty() && (rng() % 2) == 0) {
                    lean_object * ch = pool[rng() % pool.size()];
                    if (ch->m_rc > 0) ch->m_rc += 1;
                    lean_closure_arg_cptr(obj)[j] = ch;
                }
            }
        } else if (kind == 6) {
            obj = (rng() & 1) ? alloc_string(16) : alloc_sarray(24);
        } else {
            // Re-entrant LeanExternal holding an owned sub-tree freed via fast_dec_ref_cold inside finalizer!
            lean_object * payload = alloc_ctor(3, 2);
            lean_ctor_obj_cptr(payload)[0] = alloc_string(8);
            lean_ctor_obj_cptr(payload)[1] = alloc_ctor(4, 0);
            obj = alloc_external(&ext_cls, payload);
        }
        pool.push_back(obj);
    }

    for (lean_object * o : pool) {
        dec_ref_model(o);
    }
    CHECK(g_live_small.load() == 0 && g_live_big.load() == 0);
    CHECK(g_external_finalized.load() > 100);
    std::free(persist);
}

void test_multithreaded_atomic_rc() {
    reset_counters();
    lean_external_class ext_cls{reentrant_finalize};

    constexpr int kThreads = 8;
    constexpr int kRoots = 4000;
    std::vector<lean_object *> roots(kRoots);

    for (int i = 0; i < kRoots; ++i) {
        // MT convention: m_rc = -kThreads means refcount == kThreads.
        if (i % 10 == 0) {
            // MT exotic LeanRef -> verifies m_rc == 0 preserved when handed to stock_del_core!
            lean_object * inner = alloc_ctor(1, 2, -1);
            lean_ctor_obj_cptr(inner)[0] = alloc_string(10, -1);
            lean_ctor_obj_cptr(inner)[1] = alloc_ctor(0, 0, -1);
            roots[i] = alloc_ref(inner, -kThreads);
        } else if (i % 10 == 1) {
            roots[i] = alloc_external(&ext_cls, nullptr, -kThreads);
        } else {
            lean_object * a = alloc_array(4, -1);
            for (size_t j = 0; j < 4; ++j) {
                lean_array_cptr(a)[j] = alloc_ctor(2, 1, -1);
                lean_ctor_obj_cptr(lean_array_cptr(a)[j])[0] = alloc_string(8, -1);
            }
            lean_object * top = alloc_ctor(3, 2, -kThreads);
            lean_ctor_obj_cptr(top)[0] = a;
            lean_ctor_obj_cptr(top)[1] = alloc_closure(2, -1);
            roots[i] = top;
        }
    }

    std::vector<std::thread> workers;
    workers.reserve(kThreads);
    for (int t = 0; t < kThreads; ++t) {
        workers.emplace_back([&, t]() {
            // Stagger access order to maximize cross-thread contention.
            for (int k = 0; k < kRoots; ++k) {
                int idx = (k + t * 503) % kRoots;
                fast_dec_ref_cold(roots[idx]);
            }
        });
    }
    for (auto & th : workers) {
        th.join();
    }

        // Also test ST parent holding an MT child (exercises ST -> MT child delegation)!
        lean_object * mt_child = alloc_ref(alloc_ctor(2, 0, -1), -1);
        lean_object * st_parent = alloc_ctor(4, 1, /*rc=*/1);
        lean_ctor_obj_cptr(st_parent)[0] = mt_child;
        fast_dec_ref_cold(st_parent);
        CHECK(g_live_small.load() == 0 && g_live_big.load() == 0);
        CHECK(g_mt_exotic_rc_was_zero.load() == 801);
        CHECK(g_external_finalized.load() == 400);
    }

lean_object * build_expr_tree(int depth, std::mt19937_64 & rng) {
    if (depth <= 0) {
        return (rng() & 1) ? alloc_ctor(0, 0) : alloc_string(16);
    }
    if ((rng() % 6) == 0) {
        lean_object * a = alloc_array(4);
        for (size_t i = 0; i < 4; ++i) {
            lean_array_cptr(a)[i] = build_expr_tree(depth - 2, rng);
        }
        return a;
    }
    lean_object * node = alloc_ctor(5, 2);
    lean_ctor_obj_cptr(node)[0] = build_expr_tree(depth - 1, rng);
    lean_ctor_obj_cptr(node)[1] = build_expr_tree(depth - 1, rng);
    return node;
}

void run_benchmark() {
    constexpr int kRounds = 20;
    constexpr int kTreesPerRound = 80;
    constexpr int kDepth = 10;

    double ms_stock = 0.0;
    double ms_fast = 0.0;
    std::mt19937_64 rng1(777), rng2(777);

    // Interleave stock and fast rounds to eliminate allocator free-list warm-order bias.
    for (int r = 0; r < kRounds; ++r) {
        std::vector<lean_object *> stock_trees(kTreesPerRound), fast_trees(kTreesPerRound);
        for (int i = 0; i < kTreesPerRound; ++i) {
            stock_trees[i] = build_expr_tree(kDepth, rng1);
            fast_trees[i] = build_expr_tree(kDepth, rng2);
        }
        if ((r & 1) == 0) {
            auto t0 = std::chrono::steady_clock::now();
            for (lean_object * tr : stock_trees) stock_dec_ref_cold(tr);
            auto t1 = std::chrono::steady_clock::now();
            for (lean_object * tr : fast_trees) fast_dec_ref_cold(tr);
            auto t2 = std::chrono::steady_clock::now();
            ms_stock += std::chrono::duration<double, std::milli>(t1 - t0).count();
            ms_fast += std::chrono::duration<double, std::milli>(t2 - t1).count();
        } else {
            auto t0 = std::chrono::steady_clock::now();
            for (lean_object * tr : fast_trees) fast_dec_ref_cold(tr);
            auto t1 = std::chrono::steady_clock::now();
            for (lean_object * tr : stock_trees) stock_dec_ref_cold(tr);
            auto t2 = std::chrono::steady_clock::now();
            ms_fast += std::chrono::duration<double, std::milli>(t1 - t0).count();
            ms_stock += std::chrono::duration<double, std::milli>(t2 - t1).count();
        }
    }

    CHECK(g_live_small.load() == 0 && g_live_big.load() == 0);
    std::printf(
        "FAST_RC MALLOC/FREE BENCH (%d rounds x %d trees depth %d): "
        "stock_intrusive=%.2f ms, fast_lifo=%.2f ms (%.2fx faster)\n",
        kRounds, kTreesPerRound, kDepth, ms_stock, ms_fast, ms_stock / ms_fast);

    // Pure-CPU arena benchmark (isolates lean_dec_ref_cold CPU from macOS std::free).
    // Uses a no-op free callback to approximate mimalloc's 4-cycle TLS fast free.
    {
        static uint64_t arena_freed = 0;
        auto noop_free = [](lean_object * p) noexcept { arena_freed += p->m_tag + 1u; };
        constexpr int kNodes = 200000;
        std::vector<lean_ctor_object *> nodes(kNodes);
        std::vector<uint8_t> slab(static_cast<size_t>(kNodes) * (sizeof(lean_ctor_object) + 2 * sizeof(void *)));
        size_t stride = sizeof(lean_ctor_object) + 2 * sizeof(void *);
        auto init_tree = [&]() {
            for (int i = 0; i < kNodes; ++i) {
                auto * c = reinterpret_cast<lean_ctor_object *>(slab.data() + static_cast<size_t>(i) * stride);
                c->m_header.m_rc = 1;
                c->m_header.m_cs_sz = static_cast<unsigned>(stride);
                c->m_header.m_tag = 5;
                int l = 2 * i + 1;
                int r = 2 * i + 2;
                c->m_header.m_other = (l < kNodes ? 1u : 0u) + (r < kNodes ? 1u : 0u);
                if (l < kNodes) c->m_objs[0] = reinterpret_cast<lean_object *>(slab.data() + static_cast<size_t>(l) * stride);
                if (r < kNodes) c->m_objs[1] = reinterpret_cast<lean_object *>(slab.data() + static_cast<size_t>(r) * stride);
                nodes[i] = c;
            }
        };

        auto stock_arena_del = [&](lean_object * root) noexcept {
            lean_object * todo = nullptr;
            lean_object * o = root;
            while (true) {
                unsigned n = lean_ctor_num_objs(o);
                lean_object ** objs = lean_ctor_obj_cptr(o);
                for (unsigned i = 0; i < n; ++i) {
                    lean_object * ci = objs[i];
                    if (!lean_is_scalar(ci)) {
                        int rc = lean_internal_get_rc(ci);
                        if (rc > 1) {
                            lean_internal_sub_rc(ci, 1);
                        } else if (rc == 1) {
                            stock_set_next(ci, todo);
                            todo = ci;
                        }
                    }
                }
                noop_free(o);
                if (todo == nullptr) return;
                o = todo;
                todo = stock_get_next(o);
            }
        };

        double a_stock = 0.0, a_fast = 0.0;
        for (int rep = 0; rep < 30; ++rep) {
            init_tree();
            auto s0 = std::chrono::steady_clock::now();
            stock_arena_del(&nodes[0]->m_header);
            auto s1 = std::chrono::steady_clock::now();
            a_stock += std::chrono::duration<double, std::milli>(s1 - s0).count();

            init_tree();
            auto f0 = std::chrono::steady_clock::now();
            lean::fast_rc::dec_ref_cold_fast(&nodes[0]->m_header, noop_free, noop_free, stock_arena_del);
            auto f1 = std::chrono::steady_clock::now();
            a_fast += std::chrono::duration<double, std::milli>(f1 - f0).count();
        }
        std::printf(
            "FAST_RC PURE-CPU ARENA BENCH (30 x %d nodes, sink=%llu): "
            "stock_intrusive=%.2f ms, fast_lifo=%.2f ms (%.2fx faster)\n",
            kNodes, static_cast<unsigned long long>(arena_freed),
            a_stock, a_fast, a_stock / a_fast);
    }
}

} // namespace

int main(int argc, char ** argv) {
    test_basic_and_persistent();
    test_deep_spines_and_wide_overflow();
    test_mixed_dag_and_reentrant_external();
    test_multithreaded_atomic_rc();

    std::printf("ALL FAST_RC UNIT + 500K SPINE + OVERFLOW + MIXED DAG + 8-THREAD MT TESTS PASSED\n");
    if (argc > 1 && std::strcmp(argv[1], "--bench") == 0) {
        run_benchmark();
    }
    return 0;
}
