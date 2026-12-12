#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <thread>
#include <vector>

// Lean v4.34 object header and tag definitions.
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

struct lean_object { int m_rc; unsigned m_cs_sz : 16; unsigned m_other : 8; unsigned m_tag : 8; };
struct lean_ctor_object { lean_object m_header; lean_object * m_objs[]; };
struct lean_array_object { lean_object m_header; size_t m_size; size_t m_capacity; lean_object * m_data[]; };
struct lean_sarray_object { lean_object m_header; size_t m_size; size_t m_capacity; uint8_t m_data[]; };
struct lean_string_object { lean_object m_header; size_t m_size; size_t m_capacity; size_t m_length; char m_data[]; };
struct lean_closure_object { lean_object m_header; void * m_fun; uint16_t m_arity; uint16_t m_num_fixed; lean_object * m_objs[]; };
struct lean_ref_object { lean_object m_header; lean_object * m_value; };
struct lean_external_class { void (*m_finalize)(void *); };
struct lean_external_object { lean_object m_header; lean_external_class * m_class; void * m_data; };

static inline bool lean_is_scalar(lean_object * o) { return (reinterpret_cast<uintptr_t>(o) & 1u) == 1u; }
static inline lean_object * lean_box(size_t n) { return reinterpret_cast<lean_object *>((n << 1) | 1u); }
static inline uint8_t lean_ptr_tag(lean_object * o) { return static_cast<uint8_t>(o->m_tag); }
static inline unsigned lean_ctor_num_objs(lean_object * o) { return o->m_other; }
static inline lean_object ** lean_ctor_obj_cptr(lean_object * o) { return reinterpret_cast<lean_ctor_object *>(o)->m_objs; }
static inline size_t lean_array_size(lean_object * o) { return reinterpret_cast<lean_array_object *>(o)->m_size; }
static inline lean_object ** lean_array_cptr(lean_object * o) { return reinterpret_cast<lean_array_object *>(o)->m_data; }
static inline unsigned lean_closure_num_fixed(lean_object * o) { return reinterpret_cast<lean_closure_object *>(o)->m_num_fixed; }
static inline lean_object ** lean_closure_arg_cptr(lean_object * o) { return reinterpret_cast<lean_closure_object *>(o)->m_objs; }
static_assert(sizeof(void *) == 8, "64-bit pointers required for Lean 48-bit intrusive free-list model");

#if defined(__cpp_lib_atomic_ref) && __cpp_lib_atomic_ref >= 201806L
static_assert(std::atomic_ref<int>::required_alignment <= alignof(lean_object));
static inline int lean_internal_get_rc(lean_object * o) noexcept {
    return std::atomic_ref<int>(o->m_rc).load(std::memory_order_relaxed);
}
static inline void lean_internal_sub_rc(lean_object * o, int sub) noexcept {
    std::atomic_ref<int>(o->m_rc).fetch_sub(sub, std::memory_order_relaxed);
}
static inline int lean_rc_mt_fetch_add(lean_object * o, int add) noexcept {
    return std::atomic_ref<int>(o->m_rc).fetch_add(add, std::memory_order_acq_rel);
}
#else
static inline int lean_internal_get_rc(lean_object * o) noexcept {
    return __atomic_load_n(&o->m_rc, __ATOMIC_RELAXED);
}
static inline void lean_internal_sub_rc(lean_object * o, int sub) noexcept {
    __atomic_sub_fetch(&o->m_rc, sub, __ATOMIC_RELAXED);
}
static inline int lean_rc_mt_fetch_add(lean_object * o, int add) noexcept {
    return __atomic_fetch_add(&o->m_rc, add, __ATOMIC_ACQ_REL);
}
#endif

#ifdef LEAN_FAST_RC_TEST_NO_MIMALLOC
#  undef LEAN_MIMALLOC
#endif

#include "fast_rc_del.h"

namespace {

std::atomic<int64_t> g_live_small{0}, g_live_big{0}, g_stock_calls{0}, g_external_finalized{0}, g_mt_exotic_rc_zero{0};

void require(bool cond, char const * msg, int line) {
    if (!cond) { std::fprintf(stderr, "FAIL line %d: %s\n", line, msg); std::abort(); }
}
#define CHECK(cond) require((cond), #cond, __LINE__)

template <typename ObjT>
ObjT * alloc_raw(unsigned tag, unsigned other, size_t extra_bytes, int rc, bool is_big, unsigned cs_sz = 0) {
    size_t sz = sizeof(ObjT) + extra_bytes;
    auto * o = static_cast<ObjT *>(std::malloc(sz));
    CHECK(o != nullptr);
    o->m_header.m_rc = rc;
    o->m_header.m_cs_sz = cs_sz;
    o->m_header.m_other = other;
    o->m_header.m_tag = tag;
    if (rc != 0) (is_big ? g_live_big : g_live_small).fetch_add(1, std::memory_order_relaxed);
    return o;
}

lean_object * alloc_ctor(unsigned tag, unsigned n, int rc = 1) {
    size_t extra = sizeof(lean_object *) * n;
    auto * o = alloc_raw<lean_ctor_object>(tag, n, extra, rc, false, static_cast<unsigned>((sizeof(lean_ctor_object) + extra) & 0xFFFFu));
    for (unsigned i = 0; i < n; ++i) o->m_objs[i] = lean_box(i);
    return &o->m_header;
}

lean_object * alloc_array(size_t n, int rc = 1) {
    auto * o = alloc_raw<lean_array_object>(LeanArray, 0, sizeof(lean_object *) * n, rc, true);
    o->m_size = o->m_capacity = n;
    for (size_t i = 0; i < n; ++i) o->m_data[i] = lean_box(i);
    return &o->m_header;
}

lean_object * alloc_closure(unsigned nf, int rc = 1) {
    auto * o = alloc_raw<lean_closure_object>(LeanClosure, 0, sizeof(lean_object *) * nf, rc, false);
    o->m_fun = nullptr;
    o->m_arity = static_cast<uint16_t>(nf + 1);
    o->m_num_fixed = static_cast<uint16_t>(nf);
    for (unsigned i = 0; i < nf; ++i) o->m_objs[i] = lean_box(i);
    return &o->m_header;
}

lean_object * alloc_string(size_t len, int rc = 1) {
    auto * o = alloc_raw<lean_string_object>(LeanString, 0, len + 1, rc, true);
    o->m_size = o->m_capacity = len + 1;
    o->m_length = len;
    std::memset(o->m_data, 'a', len);
    o->m_data[len] = '\0';
    return &o->m_header;
}

lean_object * alloc_sarray(size_t len, int rc = 1) {
    auto * o = alloc_raw<lean_sarray_object>(LeanScalarArray, 1, len, rc, true);
    o->m_size = o->m_capacity = len;
    return &o->m_header;
}

lean_object * alloc_ref(lean_object * val, int rc = 1) {
    auto * o = alloc_raw<lean_ref_object>(LeanRef, 0, 0, rc, false, static_cast<unsigned>(sizeof(lean_ref_object)));
    o->m_value = val;
    return &o->m_header;
}

lean_object * alloc_external(lean_external_class * cls, void * data, int rc = 1) {
    auto * o = alloc_raw<lean_external_object>(LeanExternal, 0, 0, rc, false, static_cast<unsigned>(sizeof(lean_external_object)));
    o->m_class = cls;
    o->m_data = data;
    return &o->m_header;
}

void free_small_tracked(lean_object * o) noexcept {
    CHECK(o->m_tag <= LeanMaxCtorTag || o->m_tag == LeanClosure || o->m_tag == LeanRef || o->m_tag == LeanExternal);
    g_live_small.fetch_sub(1, std::memory_order_relaxed);
    std::free(o);
}

void free_big_tracked(lean_object * o) noexcept {
    CHECK(o->m_tag == LeanArray || o->m_tag == LeanString || o->m_tag == LeanScalarArray);
    g_live_big.fetch_sub(1, std::memory_order_relaxed);
    std::free(o);
}

// Model of stock Lean intrusive 48-bit lean_del_core / lean_dec_ref_cold.
static inline void stock_set_next(lean_object * o, lean_object * next) noexcept {
    uintptr_t v = reinterpret_cast<uintptr_t>(next);
    o->m_rc = static_cast<int>(static_cast<uint32_t>(v & 0xFFFFFFFFULL));
    o->m_cs_sz = static_cast<unsigned>((v >> 32) & 0xFFFFULL);
}

static inline lean_object * stock_get_next(lean_object * o) noexcept {
    return reinterpret_cast<lean_object *>(static_cast<uintptr_t>(static_cast<uint32_t>(o->m_rc)) |
                                           (static_cast<uintptr_t>(o->m_cs_sz) << 32));
}

static inline void stock_dec_push(lean_object * c, lean_object *& todo) noexcept {
    if (lean_is_scalar(c)) return;
    int rc = lean_internal_get_rc(c);
    if (rc > 1) lean_internal_sub_rc(c, 1);
    else if (rc == 1) { stock_set_next(c, todo); todo = c; }
    else if (rc < 0 && lean_rc_mt_fetch_add(c, 1) == -1) {
        stock_set_next(c, todo);
        todo = c;
    }
}

__attribute__((noinline)) lean_object * stock_del_core_other(lean_object * o, uint8_t tag, lean_object * todo) noexcept {
    if (tag == LeanArray) {
        for (size_t i = 0, sz = lean_array_size(o); i < sz; ++i) stock_dec_push(lean_array_cptr(o)[i], todo);
        free_big_tracked(o);
    } else if (tag == LeanClosure) {
        for (unsigned i = 0, nf = lean_closure_num_fixed(o); i < nf; ++i) stock_dec_push(lean_closure_arg_cptr(o)[i], todo);
        free_small_tracked(o);
    } else if (tag == LeanString || tag == LeanScalarArray) {
        free_big_tracked(o);
    } else if (tag == LeanRef) {
        if (lean_internal_get_rc(o) == 0) g_mt_exotic_rc_zero.fetch_add(1, std::memory_order_relaxed);
        stock_dec_push(reinterpret_cast<lean_ref_object *>(o)->m_value, todo);
        free_small_tracked(o);
    } else if (tag == LeanExternal) {
        if (lean_internal_get_rc(o) == 0) g_mt_exotic_rc_zero.fetch_add(1, std::memory_order_relaxed);
        auto * ext = reinterpret_cast<lean_external_object *>(o);
        ext->m_class->m_finalize(ext->m_data);
        free_small_tracked(o);
    } else {
        CHECK(false);
    }
    return todo;
}

void stock_del_core(lean_object * o) noexcept {
    g_stock_calls.fetch_add(1, std::memory_order_relaxed);
    lean_object * todo = nullptr;
    while (true) {
        uint8_t tag = lean_ptr_tag(o);
        if (tag <= LeanMaxCtorTag) {
            for (unsigned i = 0, n = lean_ctor_num_objs(o); i < n; ++i) stock_dec_push(lean_ctor_obj_cptr(o)[i], todo);
            free_small_tracked(o);
        } else {
            todo = stock_del_core_other(o, tag, todo);
        }
        if (todo == nullptr) return;
        o = todo;
        todo = stock_get_next(o);
    }
}

void stock_dec_ref_cold(lean_object * o) noexcept {
    if (lean_internal_get_rc(o) == 1) stock_del_core(o);
    else if (lean_rc_mt_fetch_add(o, 1) == -1) stock_del_core(o);
}

void fast_dec_ref_cold(lean_object * o) {
    lean::fast_rc::dec_ref_cold_fast(o, free_small_tracked, free_big_tracked, stock_dec_ref_cold);
}

void dec_ref_model(lean_object * o) {
    if (lean_is_scalar(o)) return;
    int rc = lean_internal_get_rc(o);
    if (rc > 1) lean_internal_sub_rc(o, 1);
    else if (rc != 0) fast_dec_ref_cold(o);
}

void reset_counters() {
    g_live_small = g_live_big = g_stock_calls = g_external_finalized = g_mt_exotic_rc_zero = 0;
}

void test_basic_and_persistent() {
    reset_counters();
    lean_object * p_ctor = alloc_ctor(0, 0, 0);
    lean_object * p_str  = alloc_string(8, 0);
#if defined(LEAN_MIMALLOC) && !defined(LEAN_LAZY_RC)
    fast_dec_ref_cold(p_ctor);
    fast_dec_ref_cold(p_str);
    CHECK(p_ctor->m_rc == 0 && p_str->m_rc == 0);

    lean_object * shared = alloc_ctor(1, 0, 3);
    fast_dec_ref_cold(shared);
    CHECK(shared->m_rc == 2 && g_live_small == 1);
    fast_dec_ref_cold(shared);
    CHECK(shared->m_rc == 1 && g_live_small == 1);
    fast_dec_ref_cold(shared);
    CHECK(g_live_small == 0);
#endif

    fast_dec_ref_cold(alloc_ctor(0, 0));
    fast_dec_ref_cold(alloc_string(32));
    fast_dec_ref_cold(alloc_sarray(64));
    lean_object * clos = alloc_closure(2);
    lean_closure_arg_cptr(clos)[0] = alloc_string(16);
    lean_closure_arg_cptr(clos)[1] = alloc_ctor(0, 0);
    fast_dec_ref_cold(clos);
    CHECK(g_live_small == 0 && g_live_big == 0);
#if defined(LEAN_MIMALLOC) && !defined(LEAN_LAZY_RC)
    CHECK(g_stock_calls == 0);
#else
    CHECK(g_stock_calls == 4);
#endif

    lean_object * dup = alloc_ctor(2, 0, 2);
    lean_object * pair = alloc_ctor(3, 2);
    lean_ctor_obj_cptr(pair)[0] = dup;
    lean_ctor_obj_cptr(pair)[1] = dup;
    fast_dec_ref_cold(pair);
    CHECK(g_live_small == 0);

    std::free(p_ctor);
    std::free(p_str);
}

void test_deep_spines_and_wide_overflow() {
    reset_counters();
    // 500k scalar-head List spine + 500k heap-leaf List spine (both must keep sp <= 1, 0 overflow).
    for (int mode = 0; mode < 2; ++mode) {
        lean_object * cur = alloc_ctor(0, 0);
        for (int i = 0; i < 500000; ++i) {
            lean_object * node = alloc_ctor(1, 2);
            lean_ctor_obj_cptr(node)[0] = (mode == 0)
                ? lean_box(static_cast<size_t>(i))
                : ((i & 1) ? alloc_string(16) : alloc_ctor(0, 0));
            lean_ctor_obj_cptr(node)[1] = cur;
            cur = node;
        }
        fast_dec_ref_cold(cur);
        CHECK(g_live_small == 0 && g_live_big == 0);
#if defined(LEAN_MIMALLOC) && !defined(LEAN_LAZY_RC)
        CHECK(g_stock_calls == 0);
#else
        CHECK(g_stock_calls > 0);
#endif
    }

    // Wide 2,000-element Array overflowing stk[256] with both retained and post-overflow dying shared children.
    lean_object * shared_retained = alloc_ctor(5, 0, 201);
    lean_object * shared_released = alloc_ctor(6, 1, 200);
    lean_ctor_obj_cptr(shared_released)[0] = alloc_string(20);
    lean_object * arr = alloc_array(2000);
    for (size_t i = 0; i < 2000; ++i) {
        lean_object * child = alloc_ctor(7, 2);
        lean_ctor_obj_cptr(child)[0] = (i % 10 == 5) ? shared_released : alloc_string(12);
        lean_ctor_obj_cptr(child)[1] = (i % 10 == 0) ? shared_retained : alloc_ctor(8, 0);
        lean_array_cptr(arr)[i] = child;
    }
    fast_dec_ref_cold(arr);
    CHECK(g_stock_calls > 0 && shared_retained->m_rc == 1);
    fast_dec_ref_cold(shared_retained);
    CHECK(g_live_small == 0 && g_live_big == 0);

    // 100k alternating LeanRef -> Ctor -> LeanRef chain across exotic delegation.
    lean_object * rcur = alloc_ctor(0, 0);
    for (int i = 0; i < 50000; ++i) {
        lean_object * c = alloc_ctor(1, 1);
        lean_ctor_obj_cptr(c)[0] = alloc_ref(rcur);
        rcur = c;
    }
    fast_dec_ref_cold(rcur);
    CHECK(g_live_small == 0 && g_live_big == 0);
}

void reentrant_finalize(void * data) {
    g_external_finalized.fetch_add(1, std::memory_order_relaxed);
    if (data != nullptr) fast_dec_ref_cold(static_cast<lean_object *>(data));
}

void test_mixed_dag_and_reentrant_external() {
    reset_counters();
    lean_external_class ext_cls{reentrant_finalize};
    std::mt19937_64 rng(0x123456789ABCDEFULL);
    std::vector<lean_object *> pool;
    lean_object * persist = alloc_ctor(0, 0, 0);

    auto pick_child = [&]() {
        lean_object * ch = pool[rng() % pool.size()];
        if (ch->m_rc > 0) ch->m_rc += 1;
        return ch;
    };

    for (int i = 0; i < 20000; ++i) {
        int kind = static_cast<int>(rng() % 8);
        lean_object * obj = nullptr;
        if (kind <= 3) {
            unsigned arity = static_cast<unsigned>(rng() % 5);
            obj = alloc_ctor(static_cast<unsigned>(i % 240), arity);
            for (unsigned j = 0; j < arity; ++j) {
                if (!pool.empty() && (rng() % 3) != 0) lean_ctor_obj_cptr(obj)[j] = pick_child();
                else if ((rng() % 4) == 0) lean_ctor_obj_cptr(obj)[j] = persist;
            }
        } else if (kind == 4) {
            size_t n = rng() % 12;
            obj = alloc_array(n);
            for (size_t j = 0; j < n; ++j) if (!pool.empty() && (rng() & 1) == 0) lean_array_cptr(obj)[j] = pick_child();
        } else if (kind == 5) {
            unsigned nf = static_cast<unsigned>(rng() % 6);
            obj = alloc_closure(nf);
            for (unsigned j = 0; j < nf; ++j) if (!pool.empty() && (rng() & 1) == 0) lean_closure_arg_cptr(obj)[j] = pick_child();
        } else if (kind == 6) {
            obj = (rng() & 1) ? alloc_string(16) : alloc_sarray(24);
        } else {
            lean_object * payload = alloc_ctor(3, 2);
            lean_ctor_obj_cptr(payload)[0] = alloc_string(8);
            lean_ctor_obj_cptr(payload)[1] = alloc_ctor(4, 0);
            obj = alloc_external(&ext_cls, payload);
        }
        pool.push_back(obj);
    }

    for (lean_object * o : pool) dec_ref_model(o);
    CHECK(g_live_small == 0 && g_live_big == 0 && g_external_finalized > 100);
    std::free(persist);
}

void test_multithreaded_atomic_rc() {
    reset_counters();
    lean_external_class ext_cls{reentrant_finalize};
    constexpr int kThreads = 8, kRoots = 4000;
    std::vector<lean_object *> roots(kRoots);

    for (int i = 0; i < kRoots; ++i) {
        if (i % 10 == 0) {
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
    for (int t = 0; t < kThreads; ++t) {
        workers.emplace_back([&, t]() {
            for (int k = 0; k < kRoots; ++k) fast_dec_ref_cold(roots[(k + t * 503) % kRoots]);
        });
    }
    for (auto & th : workers) th.join();

    // ST parent holding an MT child exercises ST -> MT child delegation.
    lean_object * st_parent = alloc_ctor(4, 1, 1);
    lean_ctor_obj_cptr(st_parent)[0] = alloc_ref(alloc_ctor(2, 0, -1), -1);
    fast_dec_ref_cold(st_parent);
    CHECK(g_live_small == 0 && g_live_big == 0);
    CHECK(g_mt_exotic_rc_zero == 801 && g_external_finalized == 400);
}

lean_object * build_expr_tree(int depth, std::mt19937_64 & rng) {
    if (depth <= 0) return (rng() & 1) ? alloc_ctor(0, 0) : alloc_string(16);
    if ((rng() % 6) == 0) {
        lean_object * a = alloc_array(4);
        for (size_t i = 0; i < 4; ++i) lean_array_cptr(a)[i] = build_expr_tree(depth - 2, rng);
        return a;
    }
    lean_object * node = alloc_ctor(5, 2);
    lean_ctor_obj_cptr(node)[0] = build_expr_tree(depth - 1, rng);
    lean_ctor_obj_cptr(node)[1] = build_expr_tree(depth - 1, rng);
    return node;
}

template <typename Fn>
double time_ms(Fn && fn) {
    auto t0 = std::chrono::steady_clock::now();
    fn();
    return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
}

void run_benchmark() {
    constexpr int kRounds = 20, kTrees = 80, kDepth = 10;
    double ms_stock = 0.0, ms_fast = 0.0;
    std::mt19937_64 rng1(777), rng2(777);

    for (int r = 0; r < kRounds; ++r) {
        std::vector<lean_object *> stock_trees(kTrees), fast_trees(kTrees);
        for (int i = 0; i < kTrees; ++i) {
            stock_trees[i] = build_expr_tree(kDepth, rng1);
            fast_trees[i]  = build_expr_tree(kDepth, rng2);
        }
        auto run_stock = [&] { for (lean_object * tr : stock_trees) stock_dec_ref_cold(tr); };
        auto run_fast  = [&] { for (lean_object * tr : fast_trees) fast_dec_ref_cold(tr); };
        if ((r & 1) == 0) { ms_stock += time_ms(run_stock); ms_fast += time_ms(run_fast); }
        else              { ms_fast  += time_ms(run_fast);  ms_stock += time_ms(run_stock); }
    }
    CHECK(g_live_small == 0 && g_live_big == 0);
    std::printf("FAST_RC MALLOC BENCH (%dx%d depth %d): stock=%.2f ms, fast=%.2f ms (%.2fx)\n",
                kRounds, kTrees, kDepth, ms_stock, ms_fast, ms_stock / ms_fast);

    static uint64_t sink = 0;
    auto noop_free = [](lean_object * p) noexcept { sink += p->m_tag + 1u; };
    constexpr int kNodes = 200000;
    size_t stride = sizeof(lean_ctor_object) + 2 * sizeof(void *);
    std::vector<uint8_t> slab(static_cast<size_t>(kNodes) * stride);
    auto node_at = [&](int i) { return reinterpret_cast<lean_ctor_object *>(slab.data() + static_cast<size_t>(i) * stride); };
    auto init_tree = [&]() {
        for (int i = 0; i < kNodes; ++i) {
            auto * c = node_at(i);
            c->m_header = {1, static_cast<unsigned>(stride), 0, 5};
            int l = 2 * i + 1, r = 2 * i + 2;
            c->m_header.m_other = (l < kNodes ? 1u : 0u) + (r < kNodes ? 1u : 0u);
            if (l < kNodes) c->m_objs[0] = &node_at(l)->m_header;
            if (r < kNodes) c->m_objs[1] = &node_at(r)->m_header;
        }
    };
    auto stock_arena_del = [&](lean_object * o) noexcept {
        lean_object * todo = nullptr;
        while (true) {
            for (unsigned i = 0, n = lean_ctor_num_objs(o); i < n; ++i) stock_dec_push(lean_ctor_obj_cptr(o)[i], todo);
            noop_free(o);
            if (!todo) return;
            o = todo;
            todo = stock_get_next(o);
        }
    };

    double a_stock = 0.0, a_fast = 0.0;
    for (int rep = 0; rep < 30; ++rep) {
        init_tree();
        a_stock += time_ms([&] { stock_arena_del(&node_at(0)->m_header); });
        init_tree();
        a_fast += time_ms([&] { lean::fast_rc::dec_ref_cold_fast(&node_at(0)->m_header, noop_free, noop_free, stock_arena_del); });
    }
    std::printf("FAST_RC ARENA BENCH (30x%d, sink=%llu): stock=%.2f ms, fast=%.2f ms (%.2fx)\n",
                kNodes, static_cast<unsigned long long>(sink), a_stock, a_fast, a_stock / a_fast);
}

} // namespace

int main(int argc, char ** argv) {
    test_basic_and_persistent();
    test_deep_spines_and_wide_overflow();
    test_mixed_dag_and_reentrant_external();
    test_multithreaded_atomic_rc();
#if defined(LEAN_MIMALLOC) && !defined(LEAN_LAZY_RC)
    char const * mode = "LEAN_MIMALLOC=1 (fast LIFO path)";
#else
    char const * mode = "LEAN_MIMALLOC=0 (stock fallback guard)";
#endif
    std::printf("ALL FAST_RC UNIT + 500K SPINE + OVERFLOW + MIXED DAG + 8-THREAD MT TESTS PASSED [%s]\n", mode);
    if (argc > 1 && std::strcmp(argv[1], "--bench") == 0) run_benchmark();
    return 0;
}
