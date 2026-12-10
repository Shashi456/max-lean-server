#pragma once

#include "flat_hash.h"

#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <type_traits>
#include <utility>

namespace fh_test {

constexpr uint64_t kMagicAlive = 0xA55A1337C0DECAFEULL;
constexpr uint64_t kMagicDead  = 0xDEADDEADDEADDEADULL;

[[noreturn]] inline void fail_check(char const * cond, char const * file, int line, uint64_t step) {
    std::fprintf(stderr, "CHECK FAILED at %s:%d (op=%" PRIu64 "): %s\n", file, line, step, cond);
    std::fflush(stderr);
    std::abort();
}

#define FH_CHECK_STEP(cond, step)                                                      \
    do {                                                                               \
        if (!(cond)) fh_test::fail_check(#cond, __FILE__, __LINE__, uint64_t(step));   \
    } while (false)

#define CHECK(cond) FH_CHECK_STEP((cond), 0)

// Non-trivial RAII object parameterized by Tag so flat_hash and std::unordered_* track
// independent live/ctor/dtor counts and detect leaks, double-frees, and moved-from reads.
template <typename Tag>
struct TrackedObj {
    static inline int64_t live        = 0;
    static inline int64_t total_ctors = 0;
    static inline int64_t total_dtors = 0;
    static inline int64_t peak_live   = 0;

    uint64_t magic;
    uint64_t id;
    uint32_t gen;
    uint32_t cached_hash;
    bool moved_from;

    static void record_ctor() noexcept {
        ++live;
        ++total_ctors;
        if (live > peak_live) peak_live = live;
    }

    TrackedObj() noexcept
        : magic(kMagicAlive), id(0), gen(0), cached_hash(0), moved_from(false) {
        record_ctor();
    }

    explicit TrackedObj(uint64_t id_, uint32_t gen_ = 1) noexcept
        : magic(kMagicAlive),
          id(id_),
          gen(gen_),
          cached_hash(static_cast<uint32_t>((id_ * 2654435761ULL) ^ (id_ >> 17))),
          moved_from(false) {
        record_ctor();
    }

    TrackedObj(TrackedObj const & o) noexcept
        : magic(kMagicAlive), id(o.id), gen(o.gen), cached_hash(o.cached_hash), moved_from(false) {
        CHECK(o.magic == kMagicAlive && !o.moved_from);
        record_ctor();
    }

    TrackedObj(TrackedObj && o) noexcept
        : magic(kMagicAlive), id(o.id), gen(o.gen), cached_hash(o.cached_hash), moved_from(false) {
        CHECK(o.magic == kMagicAlive && !o.moved_from);
        o.moved_from = true;
        record_ctor();
    }

    TrackedObj & operator=(TrackedObj const & o) noexcept {
        CHECK(magic == kMagicAlive && o.magic == kMagicAlive && !o.moved_from);
        id = o.id;
        gen = o.gen;
        cached_hash = o.cached_hash;
        moved_from = false;
        return *this;
    }

    TrackedObj & operator=(TrackedObj && o) noexcept {
        CHECK(magic == kMagicAlive && o.magic == kMagicAlive && !o.moved_from);
        if (this != &o) {
            id = o.id;
            gen = o.gen;
            cached_hash = o.cached_hash;
            moved_from = false;
            o.moved_from = true;
        }
        return *this;
    }

    ~TrackedObj() noexcept {
        CHECK(magic == kMagicAlive);
        magic = kMagicDead;
        --live;
        ++total_dtors;
        CHECK(live >= 0);
    }

    void assert_alive(uint64_t step = 0) const noexcept {
        FH_CHECK_STEP(magic == kMagicAlive && !moved_from, step);
    }

    bool operator==(TrackedObj const & o) const noexcept {
        CHECK(magic == kMagicAlive && o.magic == kMagicAlive && !moved_from && !o.moved_from);
        return id == o.id;
    }

    static void reset() noexcept {
        CHECK(live == 0);
        total_ctors = total_dtors = peak_live = 0;
    }
};

template <typename ObjT>
struct TrackedObjHash {
    size_t operator()(ObjT const & o) const noexcept {
        CHECK(o.magic == kMagicAlive && !o.moved_from);
        return static_cast<size_t>(o.cached_hash);
    }
};

struct ThrowingVal {
    static inline int64_t live           = 0;
    static inline int64_t fail_countdown = 0;

    uint64_t magic;
    uint64_t val;

    static void tick(char const * msg) {
        if (fail_countdown > 0 && --fail_countdown == 0) throw std::runtime_error(msg);
    }

    explicit ThrowingVal(uint64_t v = 0) : magic(kMagicAlive), val(v) {
        tick("injected ctor failure");
        ++live;
    }
    ThrowingVal(ThrowingVal const & o) : magic(kMagicAlive), val(o.val) {
        CHECK(o.magic == kMagicAlive);
        tick("injected copy failure");
        ++live;
    }
    ThrowingVal(ThrowingVal && o) : magic(kMagicAlive), val(o.val) {
        CHECK(o.magic == kMagicAlive);
        tick("injected move failure");
        ++live;
    }
    ThrowingVal & operator=(ThrowingVal const & o) {
        CHECK(magic == kMagicAlive && o.magic == kMagicAlive);
        tick("injected assign failure");
        val = o.val;
        return *this;
    }
    ~ThrowingVal() noexcept {
        CHECK(magic == kMagicAlive);
        magic = kMagicDead;
        --live;
    }
};

template <typename Key>
struct ThrowingHash {
    static inline int64_t fail_countdown = 0;
    size_t operator()(Key const & k) const {
        if (fail_countdown > 0 && --fail_countdown == 0) throw std::runtime_error("injected hash failure");
        if constexpr (std::is_integral_v<Key>) {
            return static_cast<size_t>(static_cast<uint64_t>(k) * 2654435761ULL);
        } else {
            return static_cast<size_t>(k.cached_hash);
        }
    }
};

struct MockObj {
    uint32_t kind;
    uint32_t hash_val;
    uint64_t arg0;
    uint64_t arg1;
};

struct PairPtrU32Hash {
    template <typename P>
    unsigned operator()(std::pair<P *, uint32_t> const & k) const noexcept {
        uint64_t p = static_cast<uint64_t>(reinterpret_cast<uintptr_t>(k.first));
        return static_cast<unsigned>((p >> 4) ^ (static_cast<uint64_t>(k.second) * 31ULL));
    }
};

struct PairPtrPtrHash {
    template <typename P>
    unsigned operator()(std::pair<P *, P *> const & k) const noexcept {
        unsigned a = static_cast<unsigned>(reinterpret_cast<uintptr_t>(k.first) >> 4);
        unsigned b = static_cast<unsigned>(reinterpret_cast<uintptr_t>(k.second) >> 4);
        return a * 31u + b;
    }
};

struct ShareSetHash {
    size_t operator()(void const * p) const noexcept {
        return static_cast<MockObj const *>(p)->hash_val;
    }
};

struct ShareSetEq {
    bool operator()(void const * a, void const * b) const noexcept {
        if (a == b) return true;
        auto const * oa = static_cast<MockObj const *>(a);
        auto const * ob = static_cast<MockObj const *>(b);
        return oa->kind == ob->kind && oa->arg0 == ob->arg0 && oa->arg1 == ob->arg1;
    }
};

} // namespace fh_test
