/*
Differential C++ Lockstep Equivalence Prover for `lean::flat_hash_map` & `lean::flat_hash_set`
vs `std::unordered_map` & `std::unordered_set`.

Proves behavioral equivalence, memory safety, and zero-leak / zero-double-free RAII invariants
across 1,500,000+ randomized lockstep operations PLUS pathological worst-case adversarial suites:
  1. Constant-hash (`hash(k) == 0xdeadbeef`) 100%-collision torture (full probe chains, rehashes,
     tombstone saturation, same-capacity rebuilds, full-table growth, iterator erasure).
  2. Post-finalizer & pre-finalizer Identical-H2 (same 7-bit H2 tag / same low 7 bits, distinct H1)
     AND Identical-H1 (same bucket index including wraparound across `kSentinel` mirror boundary,
     distinct & colliding H2 tags) collision torture.
  3. Exact Lean 4.34 kernel/runtime key & value types:
     - `std::pair<void*, uint32_t>` -> RAII value (`replace_rec_fn`, `for_each_fn`)
     - `std::pair<void*, void*>` set/map (`expr_eq_fn`)
     - `void*` pointer-bypass fast path (`replace_fn`, `for_each_fn`)
     - `void*` with custom structural `set_hash`/`set_eq` (`sharecommon_quick_fn`)
     - Non-trivial RAII key + RAII value (`type_checker::state` `expr_map`)
  4. Strict per-operation live object invariant (`FlatVal::live == StdVal::live == size()`) and
     magic-canary checks proving 0 leaks, 0 double-frees, 0 stale reads, 0 wrong lookups.
  5. Exception safety & self-aliasing insertion at exact growth / tombstone-rebuild boundaries.

Build & run in BOTH SIMD (SSE2 / NEON) and SCALAR modes under ASan + UBSan:
  clang++ -std=c++20 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined \
      -fno-sanitize-recover=all prove_flathash_equivalence.cpp -o /tmp/prove_fh_simd
  clang++ -std=c++20 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined \
      -fno-sanitize-recover=all -DLEAN_FLAT_HASH_FORCE_SCALAR \
      prove_flathash_equivalence.cpp -o /tmp/prove_fh_scalar
*/

#include "flat_hash.h"

#include <algorithm>
#include <array>
#include <chrono>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

[[noreturn]] void fail_check(char const * cond, char const * file, int line, uint64_t step) {
    std::fprintf(stderr, "PARITY FAILURE at %s:%d (op=%" PRIu64 "): %s\n", file, line, step, cond);
    std::fflush(stderr);
    std::abort();
}

#define PROVE_CHECK(cond, step)                                          \
    do {                                                                 \
        if (!(cond)) {                                                   \
            fail_check(#cond, __FILE__, __LINE__, static_cast<uint64_t>(step)); \
        }                                                                \
    } while (false)

constexpr uint64_t kMagicAlive = 0xA55A1337C0DECAFEULL;
constexpr uint64_t kMagicDead  = 0xDEADDEADDEADDEADULL;

// Exact inverse of lean::flat_hash_detail::finalize_hash so adversarial tests
// can control the EXACT post-finalizer H1 bucket index and 7-bit H2 tag.
inline uint64_t unfinalize_hash(uint64_t h) noexcept {
    h ^= h >> 33;
    h *= 0x4f74430c22a54005ULL; // mod-2^64 inverse of 0xff51afd7ed558ccdULL
    h ^= h >> 33;
    return h;
}

inline uint64_t make_hash_with_h1_h2(uint64_t h1_low57, uint8_t h2_7bit) noexcept {
    uint64_t target = (static_cast<uint64_t>(h2_7bit & 0x7Fu) << 57) | (h1_low57 & ((1ULL << 57) - 1ULL));
    return unfinalize_hash(target);
}

// Non-trivial refcounted-style RAII wrapper parameterized by Tag so `flat_hash`
// and `std::unordered_map` maintain independent live counts that MUST match after EVERY op.
template <typename Tag>
struct TrackedVal {
    static inline int64_t live = 0;
    static inline int64_t total_ctors = 0;
    static inline int64_t total_dtors = 0;
    static inline int64_t peak_live = 0;

    uint64_t magic;
    uint64_t payload;
    uint32_t gen;
    bool moved_from;

    static void record_ctor() noexcept {
        ++live;
        ++total_ctors;
        if (live > peak_live) peak_live = live;
    }

    TrackedVal() noexcept : magic(kMagicAlive), payload(0), gen(0), moved_from(false) {
        record_ctor();
    }

    explicit TrackedVal(uint64_t p, uint32_t g = 1) noexcept
        : magic(kMagicAlive), payload(p), gen(g), moved_from(false) {
        record_ctor();
    }

    TrackedVal(TrackedVal const & o) noexcept
        : magic(kMagicAlive), payload(o.payload), gen(o.gen), moved_from(false) {
        PROVE_CHECK(o.magic == kMagicAlive, 0);
        PROVE_CHECK(!o.moved_from, 0);
        record_ctor();
    }

    TrackedVal(TrackedVal && o) noexcept
        : magic(kMagicAlive), payload(o.payload), gen(o.gen), moved_from(false) {
        PROVE_CHECK(o.magic == kMagicAlive, 0);
        PROVE_CHECK(!o.moved_from, 0);
        o.moved_from = true;
        record_ctor();
    }

    TrackedVal & operator=(TrackedVal const & o) noexcept {
        PROVE_CHECK(magic == kMagicAlive, 0);
        PROVE_CHECK(o.magic == kMagicAlive, 0);
        PROVE_CHECK(!o.moved_from, 0);
        payload = o.payload;
        gen = o.gen;
        moved_from = false;
        return *this;
    }

    TrackedVal & operator=(TrackedVal && o) noexcept {
        PROVE_CHECK(magic == kMagicAlive, 0);
        PROVE_CHECK(o.magic == kMagicAlive, 0);
        PROVE_CHECK(!o.moved_from, 0);
        if (this != &o) {
            payload = o.payload;
            gen = o.gen;
            moved_from = false;
            o.moved_from = true;
        }
        return *this;
    }

    ~TrackedVal() noexcept {
        PROVE_CHECK(magic == kMagicAlive, 0);
        magic = kMagicDead;
        --live;
        ++total_dtors;
        PROVE_CHECK(live >= 0, 0);
    }

    void assert_alive(uint64_t step) const noexcept {
        PROVE_CHECK(magic == kMagicAlive, step);
        PROVE_CHECK(!moved_from, step);
    }

    static void reset() noexcept {
        PROVE_CHECK(live == 0, 0);
        total_ctors = 0;
        total_dtors = 0;
        peak_live = 0;
    }
};

struct FlatValTag {};
struct StdValTag {};
using FlatVal = TrackedVal<FlatValTag>;
using StdVal  = TrackedVal<StdValTag>;

// Non-trivial RAII key (models Lean `expr` / `object_ref` used as key in `type_checker.h`).
template <typename Tag>
struct TrackedKey {
    static inline int64_t live = 0;

    uint64_t magic;
    uint64_t id;
    uint32_t cached_hash;
    bool moved_from;

    explicit TrackedKey(uint64_t id_ = 0) noexcept
        : magic(kMagicAlive),
          id(id_),
          cached_hash(static_cast<uint32_t>((id_ * 2654435761ULL) ^ (id_ >> 17))),
          moved_from(false) {
        ++live;
    }

    TrackedKey(TrackedKey const & o) noexcept
        : magic(kMagicAlive), id(o.id), cached_hash(o.cached_hash), moved_from(false) {
        PROVE_CHECK(o.magic == kMagicAlive, 0);
        PROVE_CHECK(!o.moved_from, 0);
        ++live;
    }

    TrackedKey(TrackedKey && o) noexcept
        : magic(kMagicAlive), id(o.id), cached_hash(o.cached_hash), moved_from(false) {
        PROVE_CHECK(o.magic == kMagicAlive, 0);
        PROVE_CHECK(!o.moved_from, 0);
        o.moved_from = true;
        ++live;
    }

    TrackedKey & operator=(TrackedKey const & o) noexcept {
        PROVE_CHECK(magic == kMagicAlive, 0);
        PROVE_CHECK(o.magic == kMagicAlive, 0);
        PROVE_CHECK(!o.moved_from, 0);
        id = o.id;
        cached_hash = o.cached_hash;
        moved_from = false;
        return *this;
    }

    TrackedKey & operator=(TrackedKey && o) noexcept {
        PROVE_CHECK(magic == kMagicAlive, 0);
        PROVE_CHECK(o.magic == kMagicAlive, 0);
        PROVE_CHECK(!o.moved_from, 0);
        if (this != &o) {
            id = o.id;
            cached_hash = o.cached_hash;
            moved_from = false;
            o.moved_from = true;
        }
        return *this;
    }

    ~TrackedKey() noexcept {
        PROVE_CHECK(magic == kMagicAlive, 0);
        magic = kMagicDead;
        --live;
        PROVE_CHECK(live >= 0, 0);
    }

    bool operator==(TrackedKey const & o) const noexcept {
        PROVE_CHECK(magic == kMagicAlive && o.magic == kMagicAlive, 0);
        PROVE_CHECK(!moved_from && !o.moved_from, 0);
        return id == o.id;
    }
};

struct FlatKeyTag {};
struct StdKeyTag {};
using FlatKey = TrackedKey<FlatKeyTag>;
using StdKey  = TrackedKey<StdKeyTag>;

template <typename KeyT>
struct TrackedKeyHash {
    size_t operator()(KeyT const & k) const noexcept {
        PROVE_CHECK(k.magic == kMagicAlive && !k.moved_from, 0);
        return static_cast<size_t>(k.cached_hash);
    }
};

// Lean-exact hashers
struct PairPtrU32Hash {
    unsigned operator()(std::pair<void *, uint32_t> const & k) const noexcept {
        uint64_t p = static_cast<uint64_t>(reinterpret_cast<uintptr_t>(k.first));
        return static_cast<unsigned>((p >> 4) ^ (static_cast<uint64_t>(k.second) * 31ULL));
    }
};

struct PairPtrPtrHash {
    unsigned operator()(std::pair<void *, void *> const & k) const noexcept {
        unsigned a = static_cast<unsigned>(reinterpret_cast<uintptr_t>(k.first) >> 4);
        unsigned b = static_cast<unsigned>(reinterpret_cast<uintptr_t>(k.second) >> 4);
        return a * 31u + b;
    }
};

// Mock Lean object for sharecommon_quick_fn (`void*` keys with structural `set_hash` / `set_eq`).
struct ShareObj {
    uint32_t kind;
    uint32_t hash_val; // deliberately has frequent collisions across distinct payloads!
    uint64_t arg0;
    uint64_t arg1;
};

struct ShareSetHash {
    size_t operator()(void * p) const noexcept {
        return static_cast<ShareObj const *>(p)->hash_val;
    }
};

struct ShareSetEq {
    bool operator()(void * a, void * b) const noexcept {
        if (a == b) return true;
        auto const * oa = static_cast<ShareObj const *>(a);
        auto const * ob = static_cast<ShareObj const *>(b);
        return oa->kind == ob->kind && oa->arg0 == ob->arg0 && oa->arg1 == ob->arg1;
    }
};

// Pathological adversarial hashers
struct ConstantDeadbeefHash {
    uint64_t operator()(uint64_t) const noexcept {
        return 0xdeadbeefULL;
    }
};

struct PreFinalizerLow7ConstHash {
    // Low 7 bits are fixed to 0x55; upper bits vary.
    uint64_t operator()(uint64_t k) const noexcept {
        return (k << 7) | 0x55ULL;
    }
};

struct PostFinalizerIdenticalH2Hash {
    uint8_t fixed_h2;
    explicit PostFinalizerIdenticalH2Hash(uint8_t tag = 0x2Au) noexcept : fixed_h2(tag & 0x7Fu) {}
    uint64_t operator()(uint64_t k) const noexcept {
        // Every key maps to the EXACT SAME 7-bit post-finalizer H2 tag, distinct H1!
        uint64_t h1 = (k * 0x9e3779b97f4a7c15ULL) & ((1ULL << 57) - 1ULL);
        return make_hash_with_h1_h2(h1, fixed_h2);
    }
};

struct PostFinalizerIdenticalH1Hash {
    uint64_t fixed_bucket;
    uint64_t bucket_mask;
    bool collide_h2;
    PostFinalizerIdenticalH1Hash(uint64_t bucket, uint64_t mask, bool same_h2) noexcept
        : fixed_bucket(bucket), bucket_mask(mask), collide_h2(same_h2) {}
    uint64_t operator()(uint64_t k) const noexcept {
        // Every key lands on the EXACT SAME H1 bucket `(h & bucket_mask) == fixed_bucket`
        // (and optionally varies H2 across all 128 tags, or collides H2 on 2 tags).
        uint64_t high_h1 = (k << 16) & ~bucket_mask;
        uint64_t h1 = (high_h1 | (fixed_bucket & bucket_mask)) & ((1ULL << 57) - 1ULL);
        uint8_t h2 = collide_h2 ? static_cast<uint8_t>(k & 1u) : static_cast<uint8_t>(k & 0x7Fu);
        return make_hash_with_h1_h2(h1, h2);
    }
};

struct PreFinalizerIdenticalH1Hash {
    // Same low 12 bits, distinct upper bits (pre-finalizer identical bucket index).
    uint64_t operator()(uint64_t k) const noexcept {
        return (k << 12) | 0xABCu;
    }
};

struct Stats {
    uint64_t total_ops = 0;
    uint64_t full_scans = 0;
    uint64_t phases_passed = 0;
};

template <typename FlatMap, typename StdMap>
void verify_map_bijection(FlatMap const & fm, StdMap const & sm, uint64_t step) {
    PROVE_CHECK(fm.size() == sm.size(), step);
    PROVE_CHECK(fm.empty() == sm.empty(), step);
    PROVE_CHECK(FlatVal::live == static_cast<int64_t>(fm.size()), step);
    PROVE_CHECK(StdVal::live == static_cast<int64_t>(sm.size()), step);
    PROVE_CHECK(FlatVal::live == StdVal::live, step);

    size_t count = 0;
    for (auto const & kv : fm) {
        kv.second.assert_alive(step);
        auto it = sm.find(kv.first);
        PROVE_CHECK(it != sm.end(), step);
        it->second.assert_alive(step);
        PROVE_CHECK(it->second.payload == kv.second.payload, step);
        PROVE_CHECK(it->second.gen == kv.second.gen, step);
        ++count;
    }
    PROVE_CHECK(count == sm.size(), step);

    for (auto const & kv : sm) {
        auto it = fm.find(kv.first);
        PROVE_CHECK(it != fm.end(), step);
        it->second.assert_alive(step);
        PROVE_CHECK(it->second.payload == kv.second.payload, step);
        PROVE_CHECK(it->second.gen == kv.second.gen, step);
    }
}

template <typename FlatSet, typename StdSet>
void verify_set_bijection(FlatSet const & fs, StdSet const & ss, uint64_t step) {
    PROVE_CHECK(fs.size() == ss.size(), step);
    PROVE_CHECK(fs.empty() == ss.empty(), step);
    size_t count = 0;
    for (auto const & k : fs) {
        PROVE_CHECK(ss.find(k) != ss.end(), step);
        ++count;
    }
    PROVE_CHECK(count == ss.size(), step);
    for (auto const & k : ss) {
        PROVE_CHECK(fs.contains(k), step);
        PROVE_CHECK(fs.count(k) == 1, step);
    }
}

// Generic lockstep fuzz engine for any Key / Hasher on both map and set.
template <typename Key, typename KeyGenFn, typename FlatHash, typename StdHash>
void run_lockstep_map_set_fuzz(
    char const * label,
    uint64_t num_ops,
    uint64_t seed,
    KeyGenFn && gen_key,
    FlatHash fh,
    StdHash sh,
    Stats & stats) {
    FlatVal::reset();
    StdVal::reset();
    std::mt19937_64 rng(seed);

    {
        lean::flat_hash_map<Key, FlatVal, FlatHash> fm(0, fh);
        std::unordered_map<Key, StdVal, StdHash> sm(0, sh);
        lean::flat_hash_set<Key, FlatHash> fs(0, fh);
        std::unordered_set<Key, StdHash> ss(0, sh);

        for (uint64_t op = 1; op <= num_ops; ++op) {
            uint64_t act = rng() % 100;
            Key k = gen_key(rng);

            if (act < 24) {
                // emplace
                uint64_t v = rng();
                uint32_t g = static_cast<uint32_t>(op);
                auto r1 = fm.emplace(k, FlatVal(v, g));
                auto r2 = sm.emplace(k, StdVal(v, g));
                PROVE_CHECK(r1.second == r2.second, op);
                r1.first->second.assert_alive(op);
                PROVE_CHECK(r1.first->second.payload == r2.first->second.payload, op);
                PROVE_CHECK(r1.first->second.gen == r2.first->second.gen, op);

                auto s1 = fs.emplace(k);
                auto s2 = ss.emplace(k);
                PROVE_CHECK(s1.second == s2.second, op);
                PROVE_CHECK(*s1.first == *s2.first, op);
            } else if (act < 34) {
                // try_emplace
                uint64_t v = rng();
                uint32_t g = static_cast<uint32_t>(op);
                auto r1 = fm.try_emplace(k, v, g);
                auto r2 = sm.try_emplace(k, v, g);
                PROVE_CHECK(r1.second == r2.second, op);
                r1.first->second.assert_alive(op);
                PROVE_CHECK(r1.first->second.payload == r2.first->second.payload, op);

                auto s1 = fs.insert(k);
                auto s2 = ss.insert(k);
                PROVE_CHECK(s1.second == s2.second, op);
            } else if (act < 44) {
                // insert_or_assign
                uint64_t v = rng();
                uint32_t g = static_cast<uint32_t>(op);
                auto r1 = fm.insert_or_assign(k, FlatVal(v, g));
                auto r2 = sm.insert_or_assign(k, StdVal(v, g));
                PROVE_CHECK(r1.second == r2.second, op);
                r1.first->second.assert_alive(op);
                PROVE_CHECK(r1.first->second.payload == r2.first->second.payload, op);
            } else if (act < 50) {
                // operator[]
                uint64_t v = rng();
                uint32_t g = static_cast<uint32_t>(op);
                FlatVal & fv = fm[k];
                StdVal & sv = sm[k];
                fv.assert_alive(op);
                PROVE_CHECK(fv.payload == sv.payload && fv.gen == sv.gen, op);
                fv = FlatVal(v, g);
                sv = StdVal(v, g);
            } else if (act < 72) {
                // find / count / contains / at
                auto i1 = fm.find(k);
                auto i2 = sm.find(k);
                PROVE_CHECK((i1 == fm.end()) == (i2 == sm.end()), op);
                PROVE_CHECK(fm.contains(k) == (i2 != sm.end()), op);
                PROVE_CHECK(fm.count(k) == sm.count(k), op);
                if (i1 != fm.end()) {
                    i1->second.assert_alive(op);
                    PROVE_CHECK(i1->second.payload == i2->second.payload, op);
                    PROVE_CHECK(i1->second.gen == i2->second.gen, op);
                    PROVE_CHECK(fm.at(k).payload == sm.at(k).payload, op);
                } else {
                    bool threw = false;
                    try {
                        (void)fm.at(k);
                    } catch (std::out_of_range const &) {
                        threw = true;
                    }
                    PROVE_CHECK(threw, op);
                }
                PROVE_CHECK(fs.contains(k) == (ss.find(k) != ss.end()), op);
                PROVE_CHECK(fs.count(k) == ss.count(k), op);
            } else if (act < 90) {
                // erase(key)
                size_t e1 = fm.erase(k);
                size_t e2 = sm.erase(k);
                PROVE_CHECK(e1 == e2, op);

                size_t se1 = fs.erase(k);
                size_t se2 = ss.erase(k);
                PROVE_CHECK(se1 == se2, op);
            } else if (act < 94) {
                // erase(iterator)
                auto i1 = fm.find(k);
                auto i2 = sm.find(k);
                PROVE_CHECK((i1 == fm.end()) == (i2 == sm.end()), op);
                if (i1 != fm.end()) {
                    auto next_it = fm.erase(i1);
                    if (next_it != fm.end()) {
                        next_it->second.assert_alive(op);
                        PROVE_CHECK(sm.find(next_it->first) != sm.end(), op);
                    }
                    sm.erase(i2);
                }
                auto si1 = fs.find(k);
                auto si2 = ss.find(k);
                PROVE_CHECK((si1 == fs.end()) == (si2 == ss.end()), op);
                if (si1 != fs.end()) {
                    auto snext = fs.erase(si1);
                    if (snext != fs.end()) {
                        PROVE_CHECK(ss.find(*snext) != ss.end(), op);
                    }
                    ss.erase(si2);
                }
            } else if (act < 96) {
                // reserve
                size_t target = static_cast<size_t>(rng() % 2048);
                fm.reserve(target);
                fs.reserve(target);
            } else if (act == 96) {
                // rehash (including shrink-to-fit / 0)
                size_t target = (rng() % 4 == 0) ? 0 : static_cast<size_t>(rng() % 1024);
                fm.rehash(target);
                fs.rehash(target);
            } else if (act == 97 && (op % 25 == 0)) {
                // copy ctor, copy assign, self-assign, move, swap
                auto copy_m = fm;
                PROVE_CHECK(FlatVal::live == static_cast<int64_t>(fm.size() * 2), op);
                lean::flat_hash_map<Key, FlatVal, FlatHash> assigned_m(0, fh);
                assigned_m = copy_m;
                auto * self_p = &assigned_m;
                assigned_m = *self_p;
                fm.swap(assigned_m);
                auto moved_m = std::move(fm);
                PROVE_CHECK(fm.empty() && fm.capacity() == 0, op);
                fm = std::move(moved_m);

                auto copy_s = fs;
                fs = std::move(copy_s);
            } else if (act == 98 && (op % 15 == 0)) {
                // full iteration bijection + verify
                verify_map_bijection(fm, sm, op);
                verify_set_bijection(fs, ss, op);
                ++stats.full_scans;
            } else if (act == 99 && (op % 40 == 0)) {
                // full bijection then clear
                verify_map_bijection(fm, sm, op);
                verify_set_bijection(fs, ss, op);
                ++stats.full_scans;
                fm.clear();
                sm.clear();
                fs.clear();
                ss.clear();
            }

            // STRICT PER-OP INVARIANT: exact size & live RAII object parity after EVERY operation!
            PROVE_CHECK(fm.size() == sm.size(), op);
            PROVE_CHECK(fs.size() == ss.size(), op);
            PROVE_CHECK(FlatVal::live == static_cast<int64_t>(fm.size()), op);
            PROVE_CHECK(StdVal::live == static_cast<int64_t>(sm.size()), op);
            PROVE_CHECK(FlatVal::live == StdVal::live, op);
        }

        verify_map_bijection(fm, sm, num_ops);
        verify_set_bijection(fs, ss, num_ops);
        ++stats.full_scans;
    }

    PROVE_CHECK(FlatVal::live == 0, num_ops);
    PROVE_CHECK(StdVal::live == 0, num_ops);
    PROVE_CHECK(FlatVal::total_ctors == FlatVal::total_dtors, num_ops);
    PROVE_CHECK(StdVal::total_ctors == StdVal::total_dtors, num_ops);
    stats.total_ops += num_ops;
    ++stats.phases_passed;
    std::printf("  [PASS] %-44s ops=%7" PRIu64 "  peak_live=%5" PRId64 "  leaks=0\n",
                label, num_ops, FlatVal::peak_live);
}

void verify_unfinalize_bijection() {
    std::mt19937_64 rng(0x123456789ABCDEF0ULL);
    for (int i = 0; i < 10000; ++i) {
        uint64_t x = rng();
        uint64_t u = unfinalize_hash(x);
        uint64_t rt = lean::flat_hash_detail::finalize_hash(u);
        PROVE_CHECK(rt == x, i);
    }
    // Verify H1/H2 targeting helper produces exact H2 tag and exact H1 bucket.
    for (uint8_t tag = 0; tag < 128; ++tag) {
        uint64_t raw = make_hash_with_h1_h2(0x12345ULL, tag);
        uint64_t fin = lean::flat_hash_detail::finalize_hash(raw);
        PROVE_CHECK(lean::flat_hash_detail::h2_tag(fin) == static_cast<int8_t>(tag), tag);
        PROVE_CHECK((lean::flat_hash_detail::h1_index(fin) & 0xFFFFFu) == 0x12345ULL, tag);
    }
    std::printf("  [PASS] %-44s verified 10000 random + 128 H2 round-trips\n",
                "finalize_hash bijection & H1/H2 targeting");
}

// Phase 4: Exact `sharecommon_quick_fn` lockstep prover:
//   - `flat_hash_set<void*, ShareSetHash, ShareSetEq>` vs `std::unordered_set<void*, ShareSetHash, ShareSetEq>`
//   - `flat_hash_map<void*, void*>` vs `std::unordered_map<void*, void*>`
//   - Verifies pointer-hash bypass is NOT triggered when custom Hash/Eq are provided!
void run_sharecommon_lockstep(uint64_t num_ops, uint64_t seed, Stats & stats) {
    static_assert(!lean::flat_hash_detail::kBypassPtrHash<void *, ShareSetHash, ShareSetEq>,
                  "sharecommon custom hash/eq must NOT trigger raw pointer bypass");
    static_assert(lean::flat_hash_detail::kBypassPtrHash<void *, std::hash<void *>, std::equal_to<void *>>,
                  "default pointer map must use pointer bypass");

    // Arena of 4096 distinct heap objects mapping onto 128 structural equivalence classes
    // that intentionally collide onto ONLY 16 hash buckets (8 unequal classes per hash bucket!).
    std::vector<ShareObj> arena(4096);
    for (size_t i = 0; i < arena.size(); ++i) {
        uint32_t equiv_class = static_cast<uint32_t>(i % 128);
        arena[i] = ShareObj{
            equiv_class % 4,
            equiv_class % 16, // 8x structural hash collision rate!
            equiv_class * 1000003ULL,
            (equiv_class ^ 0x5Au) * 999983ULL,
        };
    }

    std::mt19937_64 rng(seed);
    lean::flat_hash_set<void *, ShareSetHash, ShareSetEq> fset(0, ShareSetHash{}, ShareSetEq{});
    std::unordered_set<void *, ShareSetHash, ShareSetEq> sset(0, ShareSetHash{}, ShareSetEq{});
    lean::flat_hash_map<void *, void *> fmap;
    std::unordered_map<void *, void *> smap;

    ShareSetEq eq{};
    for (uint64_t op = 1; op <= num_ops; ++op) {
        uint64_t act = rng() % 100;
        void * p = &arena[rng() % arena.size()];

        if (act < 45) {
            auto fr = fset.insert(p);
            auto sr = sset.insert(p);
            PROVE_CHECK(fr.second == sr.second, op);
            // Both sets MUST agree on exact canonical pointer identity!
            PROVE_CHECK(*fr.first == *sr.first, op);
            PROVE_CHECK(eq(*fr.first, p), op);

            auto fm_r = fmap.insert_or_assign(p, *fr.first);
            auto sm_r = smap.insert_or_assign(p, *sr.first);
            PROVE_CHECK(fm_r.second == sm_r.second, op);
            PROVE_CHECK(fm_r.first->second == sm_r.first->second, op);
        } else if (act < 75) {
            auto fi = fset.find(p);
            auto si = sset.find(p);
            PROVE_CHECK((fi == fset.end()) == (si == sset.end()), op);
            if (fi != fset.end()) {
                PROVE_CHECK(*fi == *si, op);
                PROVE_CHECK(eq(*fi, p), op);
            }
            auto fmi = fmap.find(p);
            auto smi = smap.find(p);
            PROVE_CHECK((fmi == fmap.end()) == (smi == smap.end()), op);
            if (fmi != fmap.end()) {
                PROVE_CHECK(fmi->second == smi->second, op);
            }
        } else if (act < 95) {
            size_t fe = fset.erase(p);
            size_t se = sset.erase(p);
            PROVE_CHECK(fe == se, op);
            size_t fme = fmap.erase(p);
            size_t sme = smap.erase(p);
            PROVE_CHECK(fme == sme, op);
        } else if (act < 98) {
            // Bijection check
            PROVE_CHECK(fset.size() == sset.size(), op);
            for (void * x : fset) {
                auto it = sset.find(x);
                PROVE_CHECK(it != sset.end() && *it == x, op);
            }
            PROVE_CHECK(fmap.size() == smap.size(), op);
            for (auto const & kv : fmap) {
                auto it = smap.find(kv.first);
                PROVE_CHECK(it != smap.end() && it->second == kv.second, op);
            }
            ++stats.full_scans;
        } else if (op % 50 == 0) {
            fset.clear();
            sset.clear();
            fmap.clear();
            smap.clear();
        }
        PROVE_CHECK(fset.size() == sset.size(), op);
        PROVE_CHECK(fmap.size() == smap.size(), op);
    }

    stats.total_ops += num_ops;
    ++stats.phases_passed;
    std::printf("  [PASS] %-44s ops=%7" PRIu64 "  canonical_ptr_parity=100%%\n",
                "sharecommon void* (custom set_hash/set_eq)", num_ops);
}

// Phase 5: Non-trivial RAII Key + RAII Value (`type_checker::state` `expr_map` pattern)
// plus self-aliasing growth and iterator-erase loops.
void run_nontrivial_key_val_lockstep(uint64_t num_ops, uint64_t seed, Stats & stats) {
    FlatVal::reset();
    StdVal::reset();
    PROVE_CHECK(FlatKey::live == 0 && StdKey::live == 0, 0);

    std::mt19937_64 rng(seed);
    {
        lean::flat_hash_map<FlatKey, FlatVal, TrackedKeyHash<FlatKey>> fm;
        std::unordered_map<StdKey, StdVal, TrackedKeyHash<StdKey>> sm;

        for (uint64_t op = 1; op <= num_ops; ++op) {
            uint64_t act = rng() % 100;
            uint64_t kid = rng() % 1024;

            if (act < 35) {
                uint64_t v = rng();
                uint32_t g = static_cast<uint32_t>(op);
                auto r1 = fm.emplace(FlatKey(kid), FlatVal(v, g));
                auto r2 = sm.emplace(StdKey(kid), StdVal(v, g));
                PROVE_CHECK(r1.second == r2.second, op);
                PROVE_CHECK(r1.first->second.payload == r2.first->second.payload, op);
            } else if (act < 50) {
                uint64_t v = rng();
                uint32_t g = static_cast<uint32_t>(op);
                auto r1 = fm.insert_or_assign(FlatKey(kid), FlatVal(v, g));
                auto r2 = sm.insert_or_assign(StdKey(kid), StdVal(v, g));
                PROVE_CHECK(r1.second == r2.second, op);
                PROVE_CHECK(r1.first->second.payload == r2.first->second.payload, op);
            } else if (act < 75) {
                auto i1 = fm.find(FlatKey(kid));
                auto i2 = sm.find(StdKey(kid));
                PROVE_CHECK((i1 == fm.end()) == (i2 == sm.end()), op);
                if (i1 != fm.end()) {
                    PROVE_CHECK(i1->first.id == i2->first.id, op);
                    PROVE_CHECK(i1->second.payload == i2->second.payload, op);
                }
            } else if (act < 94) {
                size_t e1 = fm.erase(FlatKey(kid));
                size_t e2 = sm.erase(StdKey(kid));
                PROVE_CHECK(e1 == e2, op);
            } else if (act < 97) {
                // Self-aliasing value copy from existing slot inside `fm` across possible growth!
                if (!fm.empty()) {
                    auto existing = fm.begin();
                    uint64_t new_kid = 1000000ULL + op;
                    uint64_t expected_payload = existing->second.payload;
                    uint32_t expected_gen = existing->second.gen;
                    auto r1 = fm.emplace(FlatKey(new_kid), existing->second);
                    auto r2 = sm.emplace(StdKey(new_kid), StdVal(expected_payload, expected_gen));
                    PROVE_CHECK(r1.second && r2.second, op);
                    PROVE_CHECK(r1.first->second.payload == expected_payload, op);
                }
            } else if (op % 30 == 0) {
                // Copy/move roundtrip + clear
                auto cp = fm;
                PROVE_CHECK(FlatKey::live == static_cast<int64_t>(fm.size() * 2), op);
                PROVE_CHECK(FlatVal::live == static_cast<int64_t>(fm.size() * 2), op);
                fm = std::move(cp);
                fm.clear();
                sm.clear();
            }

            PROVE_CHECK(fm.size() == sm.size(), op);
            PROVE_CHECK(FlatKey::live == static_cast<int64_t>(fm.size()), op);
            PROVE_CHECK(StdKey::live == static_cast<int64_t>(sm.size()), op);
            PROVE_CHECK(FlatVal::live == static_cast<int64_t>(fm.size()), op);
            PROVE_CHECK(StdVal::live == static_cast<int64_t>(sm.size()), op);
        }
    }

    PROVE_CHECK(FlatKey::live == 0 && StdKey::live == 0, num_ops);
    PROVE_CHECK(FlatVal::live == 0 && StdVal::live == 0, num_ops);
    stats.total_ops += num_ops;
    ++stats.phases_passed;
    std::printf("  [PASS] %-44s ops=%7" PRIu64 "  peak_live=%5" PRId64 "  key+val_leaks=0\n",
                "RAII TrackedKey -> TrackedVal (expr_map)", num_ops, FlatVal::peak_live);
}

// Phase 5b: Exception-Safety Rollback Lockstep (throwing value ctor & throwing hasher mid-rehash/growth)
struct ThrowingVal {
    static inline int64_t live = 0;
    static inline int64_t fail_in = 0;
    uint64_t magic;
    uint64_t val;

    explicit ThrowingVal(uint64_t v = 0) : magic(kMagicAlive), val(v) {
        if (fail_in > 0 && --fail_in == 0) throw std::runtime_error("val ctor fail");
        ++live;
    }
    ThrowingVal(ThrowingVal const & o) : magic(kMagicAlive), val(o.val) {
        PROVE_CHECK(o.magic == kMagicAlive, 0);
        if (fail_in > 0 && --fail_in == 0) throw std::runtime_error("val copy fail");
        ++live;
    }
    ThrowingVal(ThrowingVal && o) : magic(kMagicAlive), val(o.val) {
        PROVE_CHECK(o.magic == kMagicAlive, 0);
        if (fail_in > 0 && --fail_in == 0) throw std::runtime_error("val move fail");
        ++live;
    }
    ~ThrowingVal() noexcept {
        PROVE_CHECK(magic == kMagicAlive, 0);
        magic = kMagicDead;
        --live;
    }
};

struct ThrowingHasher {
    static inline int64_t fail_in = 0;
    size_t operator()(uint64_t k) const {
        if (fail_in > 0 && --fail_in == 0) throw std::runtime_error("hash fail");
        return static_cast<size_t>(k * 2654435761ULL);
    }
};

void run_exception_rollback_suite(Stats & stats) {
    ThrowingVal::live = 0;
    ThrowingVal::fail_in = 0;
    ThrowingHasher::fail_in = 0;
    FlatVal::reset();
    uint64_t ops = 0;

    {
        lean::flat_hash_map<uint64_t, ThrowingVal> fm;
        std::unordered_map<uint64_t, uint64_t> sm;
        for (uint64_t i = 0; i < 13; ++i) {
            ++ops;
            fm.try_emplace(i, i * 100);
            sm.emplace(i, i * 100);
        }
        PROVE_CHECK(fm.capacity() == 15 && fm.size() == 13 && ThrowingVal::live == 13, ops);

        // Throw during growth-boundary insert AND at every single slot index during rehash(64)
        for (int fail_at = 1; fail_at <= 13; ++fail_at) {
            ++ops;
            ThrowingVal::fail_in = fail_at;
            bool threw = false;
            try {
                if (fail_at == 1) {
                    fm.try_emplace(999, 99900ULL);
                } else {
                    fm.rehash(64);
                }
            } catch (std::runtime_error const &) {
                threw = true;
            }
            ThrowingVal::fail_in = 0;
            PROVE_CHECK(threw, ops);
            PROVE_CHECK(fm.capacity() == 15 && fm.size() == 13 && ThrowingVal::live == 13, ops);
            for (auto const & kv : sm) {
                auto it = fm.find(kv.first);
                PROVE_CHECK(it != fm.end() && it->second.val == kv.second, ops);
            }
        }

        // Throw from Hash::operator() at every migration step inside rehash(64)
        lean::flat_hash_map<uint64_t, FlatVal, ThrowingHasher> fh;
        for (uint64_t i = 0; i < 13; ++i) {
            ++ops;
            fh.emplace(i, FlatVal(i * 7 + 1, static_cast<uint32_t>(i)));
        }
        for (int fail_at = 1; fail_at <= 13; ++fail_at) {
            ++ops;
            ThrowingHasher::fail_in = fail_at;
            bool threw = false;
            try {
                fh.rehash(64);
            } catch (std::runtime_error const &) {
                threw = true;
            }
            ThrowingHasher::fail_in = 0;
            PROVE_CHECK(threw, ops);
            PROVE_CHECK(fh.capacity() == 15 && fh.size() == 13 && FlatVal::live == 13, ops);
            for (uint64_t i = 0; i < 13; ++i) {
                auto it = fh.find(i);
                PROVE_CHECK(it != fh.end(), ops);
                it->second.assert_alive(ops);
                PROVE_CHECK(it->second.payload == i * 7 + 1, ops);
            }
        }
    }
    PROVE_CHECK(ThrowingVal::live == 0 && FlatVal::live == 0, ops);
    stats.total_ops += ops;
    ++stats.phases_passed;
    std::printf("  [PASS] %-44s ops=%7" PRIu64 "  strong rollback across 26 injected throws\n",
                "Phase 5b: Exception-safety rollback", ops);
}

// Phase 6: Pathological Worst-Case Adversarial Collision & Boundary Torture
void run_pathological_adversarial_suite(uint64_t scale_ops, uint64_t seed, Stats & stats) {
    // 6a. Constant-hash 0xdeadbeef 100%-collision torture (growth 0->15->31->63->127->255->511->1023 + tombstone churn!)
    {
        FlatVal::reset();
        StdVal::reset();
        lean::flat_hash_map<uint64_t, FlatVal, ConstantDeadbeefHash> fm;
        std::unordered_map<uint64_t, StdVal> sm;
        lean::flat_hash_set<uint64_t, ConstantDeadbeefHash> fs;
        std::unordered_set<uint64_t> ss;

        uint64_t ops = 0;
        // Grow from 0 all the way past cap=1023 (900 colliding keys all hashing to 0xdeadbeef!).
        for (uint64_t k = 0; k < 900; ++k) {
            ++ops;
            auto r1 = fm.emplace(k, FlatVal(k * 131 + 7, static_cast<uint32_t>(k)));
            auto r2 = sm.emplace(k, StdVal(k * 131 + 7, static_cast<uint32_t>(k)));
            PROVE_CHECK(r1.second && r2.second, ops);
            PROVE_CHECK(fs.insert(k).second && ss.insert(k).second, ops);
            PROVE_CHECK(FlatVal::live == static_cast<int64_t>(fm.size()), ops);
        }
        PROVE_CHECK(fm.capacity() >= 1023, ops);
        verify_map_bijection(fm, sm, ops);
        verify_set_bijection(fs, ss, ops);

        // Delete 750 keys in alternating patterns (creates dense tombstones inside single 900-element probe chain!)
        for (uint64_t k = 0; k < 900; ++k) {
            if ((k % 6) != 0) {
                ++ops;
                PROVE_CHECK(fm.erase(k) == 1 && sm.erase(k) == 1, ops);
                PROVE_CHECK(fs.erase(k) == 1 && ss.erase(k) == 1, ops);
                PROVE_CHECK(FlatVal::live == static_cast<int64_t>(fm.size()), ops);
            }
        }
        verify_map_bijection(fm, sm, ops);
        verify_set_bijection(fs, ss, ops);

        // Repeatedly churn tombstones to trigger same-capacity tombstone-purge rebuilds
        // (`m_size <= max_load(m_cap) >> 1`) while verifying 100% lookup integrity on surviving keys!
        uint64_t next_k = 10000;
        for (int wave = 0; wave < 20; ++wave) {
            std::vector<uint64_t> wave_keys;
            wave_keys.reserve(250);
            for (int i = 0; i < 250; ++i) {
                ++ops;
                uint64_t k = next_k++;
                PROVE_CHECK(fm.emplace(k, FlatVal(k ^ 0xF0F0ULL, wave)).second, ops);
                PROVE_CHECK(sm.emplace(k, StdVal(k ^ 0xF0F0ULL, wave)).second, ops);
                PROVE_CHECK(fs.insert(k).second && ss.insert(k).second, ops);
                wave_keys.push_back(k);
            }
            for (uint64_t k : wave_keys) {
                ++ops;
                PROVE_CHECK(fm.erase(k) == 1 && sm.erase(k) == 1, ops);
                PROVE_CHECK(fs.erase(k) == 1 && ss.erase(k) == 1, ops);
            }
            // Verify every original surviving key is still findable across the tombstone chain!
            for (uint64_t k = 0; k < 900; k += 6) {
                ++ops;
                auto it = fm.find(k);
                PROVE_CHECK(it != fm.end() && it->second.payload == k * 131 + 7, ops);
                PROVE_CHECK(fs.contains(k), ops);
            }
        }
        // Erase remaining entries via iterator loop!
        for (auto it = fm.begin(); it != fm.end();) {
            ++ops;
            uint64_t k = it->first;
            it = fm.erase(it);
            PROVE_CHECK(sm.erase(k) == 1, ops);
            PROVE_CHECK(FlatVal::live == static_cast<int64_t>(fm.size()), ops);
        }
        PROVE_CHECK(fm.empty() && sm.empty() && FlatVal::live == 0, ops);
        stats.total_ops += ops;
        ++stats.phases_passed;
        std::printf("  [PASS] %-44s ops=%7" PRIu64 "  100%%-collision cap>=1023 + tombstone churn\n",
                    "Constant-hash 0xdeadbeef deterministic", ops);
    }

    // Randomized lockstep fuzz under Constant-hash 0xdeadbeef (smaller key domain to maximize collision chains)
    run_lockstep_map_set_fuzz<uint64_t>(
        "Constant-hash 0xdeadbeef lockstep fuzz",
        scale_ops / 2,
        seed ^ 0x1111ULL,
        [](std::mt19937_64 & r) { return r() % 256; },
        ConstantDeadbeefHash{},
        std::hash<uint64_t>{},
        stats);

    // 6b. Pre-finalizer identical low-7-bits AND Post-finalizer identical 7-bit H2 tag torture
    run_lockstep_map_set_fuzz<uint64_t>(
        "Pre-finalizer identical low-7-bit H2",
        scale_ops / 2,
        seed ^ 0x2222ULL,
        [](std::mt19937_64 & r) { return r() % 1024; },
        PreFinalizerLow7ConstHash{},
        std::hash<uint64_t>{},
        stats);

    for (uint8_t tag : {uint8_t(0x00), uint8_t(0x7F)}) {
        char buf[64];
        std::snprintf(buf, sizeof(buf), "Post-finalizer identical H2=0x%02X", tag);
        run_lockstep_map_set_fuzz<uint64_t>(
            buf,
            scale_ops / 2,
            seed ^ (0x3300ULL + tag),
            [](std::mt19937_64 & r) { return r() % 1024; },
            PostFinalizerIdenticalH2Hash(tag),
            std::hash<uint64_t>{},
            stats);
    }

    // 6c. Identical-H1 collision torture:
    //   - Bucket 0, distinct H2 tags
    //   - Bucket 63 (wraparound across kSentinel into mirrored ctrl[cap+1..cap+15] at cap=63!), distinct H2
    //   - Bucket 60 (straddles kSentinel at cap=63!), colliding H2 tags (2 tags -> 50% false SIMD tag hits!)
    //   - Pre-finalizer identical low-12-bit H1
    run_lockstep_map_set_fuzz<uint64_t>(
        "Post-finalizer identical H1 (bucket 0)",
        scale_ops / 2,
        seed ^ 0x4444ULL,
        [](std::mt19937_64 & r) { return r() % 384; },
        PostFinalizerIdenticalH1Hash(0, 255, false),
        std::hash<uint64_t>{},
        stats);

    run_lockstep_map_set_fuzz<uint64_t>(
        "Post-finalizer identical H1 (wrap cap-1)",
        scale_ops / 2,
        seed ^ 0x5555ULL,
        [](std::mt19937_64 & r) { return r() % 384; },
        PostFinalizerIdenticalH1Hash(63, 63, false),
        std::hash<uint64_t>{},
        stats);

    run_lockstep_map_set_fuzz<uint64_t>(
        "Post-finalizer identical H1+H2 (wrap)",
        scale_ops / 2,
        seed ^ 0x6666ULL,
        [](std::mt19937_64 & r) { return r() % 256; },
        PostFinalizerIdenticalH1Hash(60, 63, true),
        std::hash<uint64_t>{},
        stats);

    run_lockstep_map_set_fuzz<uint64_t>(
        "Pre-finalizer identical H1 (low 12b)",
        scale_ops / 2,
        seed ^ 0x7777ULL,
        [](std::mt19937_64 & r) { return r() % 1024; },
        PreFinalizerIdenticalH1Hash{},
        std::hash<uint64_t>{},
        stats);

    // 6d. Exact capacity-cliff & wraparound `was_never_full` tombstone boundary torture
    {
        FlatVal::reset();
        StdVal::reset();
        uint64_t ops = 0;
        for (size_t cap : {size_t(15), size_t(31), size_t(63), size_t(127)}) {
            size_t ml = lean::flat_hash_detail::max_load(cap);
            for (size_t offset = 0; offset < 16; ++offset) {
                size_t target_bucket = (cap + 1 - offset) & cap;
                PostFinalizerIdenticalH1Hash h(target_bucket, cap, false);
                lean::flat_hash_map<uint64_t, FlatVal, PostFinalizerIdenticalH1Hash> fm(0, h);
                std::unordered_map<uint64_t, StdVal> sm;
                fm.reserve(ml);
                ++ops;
                PROVE_CHECK(fm.capacity() == cap, ops);

                // Fill to exact max_load(cap) right across the wraparound boundary
                for (size_t i = 0; i < ml; ++i) {
                    ++ops;
                    PROVE_CHECK(fm.emplace(i, FlatVal(i * 17 + offset)).second, ops);
                    PROVE_CHECK(sm.emplace(i, StdVal(i * 17 + offset)).second, ops);
                }
                PROVE_CHECK(fm.capacity() == cap && fm.size() == ml, ops);

                // Delete middle elements (forcing tombstones across wraparound) and probe tail elements!
                for (size_t i = 1; i + 1 < ml; i += 2) {
                    ++ops;
                    PROVE_CHECK(fm.erase(i) == 1 && sm.erase(i) == 1, ops);
                }
                verify_map_bijection(fm, sm, ops);

                // Re-insert new keys across the cliff (cap -> 2*cap+1 or same-cap rebuild)
                for (size_t i = 0; i < ml + 5; ++i) {
                    ++ops;
                    uint64_t k = 10000 + i;
                    PROVE_CHECK(fm.emplace(k, FlatVal(k * 3)).second, ops);
                    PROVE_CHECK(sm.emplace(k, StdVal(k * 3)).second, ops);
                }
                verify_map_bijection(fm, sm, ops);
            }
        }
        PROVE_CHECK(FlatVal::live == 0 && StdVal::live == 0, ops);
        stats.total_ops += ops;
        ++stats.phases_passed;
        std::printf("  [PASS] %-44s ops=%7" PRIu64 "  caps 15/31/63/127 x 16 wrap offsets\n",
                    "Exact capacity-cliff & wraparound", ops);
    }
}

} // namespace

int main(int argc, char ** argv) {
    std::setvbuf(stdout, nullptr, _IONBF, 0);
    uint64_t seed = 0x5EED20261210ULL;
    double scale = 1.0;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
            seed = std::strtoull(argv[++i], nullptr, 0);
        } else if (std::strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = std::strtod(argv[++i], nullptr);
            if (scale < 0.05) scale = 0.05;
        }
    }

#if LEAN_FLAT_HASH_SSE2
    char const * simd_mode = "SSE2 (16-way x86_64)";
#elif LEAN_FLAT_HASH_NEON
    char const * simd_mode = "NEON (16-way aarch64)";
#else
    char const * simd_mode = "SCALAR (LEAN_FLAT_HASH_FORCE_SCALAR)";
#endif

    std::printf("================================================================================\n");
    std::printf("Differential Lockstep Prover: lean::flat_hash_{map,set} vs std::unordered_{map,set}\n");
    std::printf("  SIMD backend : %s\n", simd_mode);
    std::printf("  Seed         : 0x%016" PRIx64 "  (scale=%.2f)\n", seed, scale);
    std::printf("================================================================================\n");

    auto t0 = std::chrono::steady_clock::now();
    Stats stats{};

    verify_unfinalize_bijection();

    auto scaled = [scale](uint64_t n) -> uint64_t {
        return std::max<uint64_t>(1000, static_cast<uint64_t>(static_cast<double>(n) * scale));
    };

    // Phase 1: General uint64_t map + set lockstep (400k ops)
    run_lockstep_map_set_fuzz<uint64_t>(
        "Phase 1: uint64_t map+set lockstep",
        scaled(400000),
        seed ^ 0xA001ULL,
        [](std::mt19937_64 & r) { return r() % 4096; },
        lean::flat_hash_detail::default_hash<uint64_t>{},
        std::hash<uint64_t>{},
        stats);

    // Phase 2: Exact Lean `replace_rec_fn` / `for_each_fn` key `std::pair<void*, uint32_t>` (250k ops)
    std::vector<uint64_t> ptr_arena(2048);
    run_lockstep_map_set_fuzz<std::pair<void *, uint32_t>>(
        "Phase 2: pair<void*,uint32_t> (replace_rec)",
        scaled(250000),
        seed ^ 0xA002ULL,
        [&ptr_arena](std::mt19937_64 & r) {
            void * p = &ptr_arena[r() % 512];
            uint32_t db = (r() % 20 == 0) ? std::numeric_limits<uint32_t>::max()
                                          : static_cast<uint32_t>(r() % 16);
            return std::make_pair(p, db);
        },
        PairPtrU32Hash{},
        PairPtrU32Hash{},
        stats);

    // Phase 3a: Exact Lean `expr_eq_fn` key `std::pair<void*, void*>` (250k ops)
    run_lockstep_map_set_fuzz<std::pair<void *, void *>>(
        "Phase 3a: pair<void*,void*> (expr_eq_fn)",
        scaled(250000),
        seed ^ 0xA003ULL,
        [&ptr_arena](std::mt19937_64 & r) {
            void * a = &ptr_arena[r() % 128];
            void * b = &ptr_arena[r() % 128];
            return std::make_pair(a, b);
        },
        PairPtrPtrHash{},
        PairPtrPtrHash{},
        stats);

    // Phase 3b: Exact Lean `replace_fn` / `for_each_fn` raw `void*` pointer-bypass path (200k ops)
    run_lockstep_map_set_fuzz<void *>(
        "Phase 3b: void* pointer-bypass (replace_fn)",
        scaled(200000),
        seed ^ 0xA004ULL,
        [&ptr_arena](std::mt19937_64 & r) -> void * {
            uint64_t idx = r() % ptr_arena.size();
            return (idx == 0) ? nullptr : static_cast<void *>(&ptr_arena[idx]);
        },
        std::hash<void *>{},
        std::hash<void *>{},
        stats);

    // Phase 4: Exact Lean `sharecommon_quick_fn` structural `void*` set_hash/set_eq (200k ops)
    run_sharecommon_lockstep(scaled(200000), seed ^ 0xA005ULL, stats);

    // Phase 5: Non-trivial RAII key + value (`type_checker::state` `expr_map`, 150k ops)
    run_nontrivial_key_val_lockstep(scaled(150000), seed ^ 0xA006ULL, stats);

    // Phase 5b: Strong exception-safety rollback on throwing value ctors & hashers
    run_exception_rollback_suite(stats);

    // Phase 6: Pathological worst-case adversarial collision & wraparound suite (~270k+ ops)
    run_pathological_adversarial_suite(scaled(60000), seed ^ 0xA007ULL, stats);

    auto t1 = std::chrono::steady_clock::now();
    double elapsed_s = std::chrono::duration<double>(t1 - t0).count();

    std::printf("================================================================================\n");
    std::printf("PROVED 100.00%% LOCKSTEP EQUIVALENCE [%s]\n", simd_mode);
    std::printf("  Total lockstep ops : %" PRIu64 "\n", stats.total_ops);
    std::printf("  Full bijection scans: %" PRIu64 "\n", stats.full_scans);
    std::printf("  Phases passed      : %" PRIu64 "\n", stats.phases_passed);
    std::printf("  RAII live at exit  : FlatVal=%" PRId64 " StdVal=%" PRId64
                " FlatKey=%" PRId64 " StdKey=%" PRId64 " (0 leaks, 0 double-frees)\n",
                FlatVal::live, StdVal::live, FlatKey::live, StdKey::live);
    std::printf("  Elapsed            : %.3f s (%.0f ops/s)\n",
                elapsed_s, static_cast<double>(stats.total_ops) / std::max(elapsed_s, 1e-6));
    std::printf("================================================================================\n");
    return 0;
}
