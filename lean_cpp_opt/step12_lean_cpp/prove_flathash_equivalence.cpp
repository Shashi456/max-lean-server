/*
Differential lockstep equivalence prover: `lean::flat_hash_{map,set}` vs `std::unordered_{map,set}`.

Exercises 1.7M+ lockstep ops per run (SIMD and scalar) with strict per-operation RAII live-count
and canary invariants across general keys, Lean kernel/runtime key/value types, exception rollback,
and pathological collision / tombstone / wraparound boundaries.
*/
#include "flat_hash_test_common.h"

#include <algorithm>
#include <cerrno>
#include <chrono>
#include <cmath>
#include <cstring>
#include <limits>
#include <random>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

using namespace fh_test;

#define PROVE_CHECK(cond, step) FH_CHECK_STEP((cond), (step))

// Exact inverse of lean::flat_hash_detail::finalize_hash for targeted H1/H2 collision generation.
inline uint64_t unfinalize_hash(uint64_t h) noexcept {
    h ^= h >> 33;
    h *= 0x4f74430c22a54005ULL; // mod-2^64 inverse of 0xff51afd7ed558ccdULL
    h ^= h >> 33;
    return h;
}

inline uint64_t make_hash_with_h1_h2(uint64_t h1_low57, uint8_t h2_7bit) noexcept {
    return unfinalize_hash((static_cast<uint64_t>(h2_7bit & 0x7Fu) << 57) | (h1_low57 & ((1ULL << 57) - 1ULL)));
}

struct FlatValTag {};
struct StdValTag {};
struct FlatKeyTag {};
struct StdKeyTag {};
using FlatVal = TrackedObj<FlatValTag>;
using StdVal  = TrackedObj<StdValTag>;
using FlatKey = TrackedObj<FlatKeyTag>;
using StdKey  = TrackedObj<StdKeyTag>;

struct ConstantDeadbeefHash {
    uint64_t operator()(uint64_t) const noexcept { return 0xdeadbeefULL; }
};

struct PreFinalizerLow7ConstHash {
    uint64_t operator()(uint64_t k) const noexcept { return (k << 7) | 0x55ULL; }
};

struct PostFinalizerIdenticalH2Hash {
    uint8_t fixed_h2;
    explicit PostFinalizerIdenticalH2Hash(uint8_t tag = 0x2Au) noexcept : fixed_h2(tag & 0x7Fu) {}
    uint64_t operator()(uint64_t k) const noexcept {
        uint64_t h1 = (k * 0x9e3779b97f4a7c15ULL) & ((1ULL << 57) - 1ULL);
        return make_hash_with_h1_h2(h1, fixed_h2);
    }
};

struct PostFinalizerIdenticalH1Hash {
    uint64_t fixed_bucket, bucket_mask;
    bool collide_h2;
    PostFinalizerIdenticalH1Hash(uint64_t bucket, uint64_t mask, bool same_h2) noexcept
        : fixed_bucket(bucket), bucket_mask(mask), collide_h2(same_h2) {}
    uint64_t operator()(uint64_t k) const noexcept {
        uint64_t h1 = (((k << 16) & ~bucket_mask) | (fixed_bucket & bucket_mask)) & ((1ULL << 57) - 1ULL);
        uint8_t h2 = collide_h2 ? static_cast<uint8_t>(k & 1u) : static_cast<uint8_t>(k & 0x7Fu);
        return make_hash_with_h1_h2(h1, h2);
    }
};

struct PreFinalizerIdenticalH1Hash {
    uint64_t operator()(uint64_t k) const noexcept { return (k << 12) | 0xABCu; }
};

struct Stats {
    uint64_t total_ops     = 0;
    uint64_t full_scans    = 0;
    uint64_t phases_passed = 0;
};

template <typename FlatMap, typename StdMap>
void verify_map_bijection(FlatMap const & fm, StdMap const & sm, uint64_t step) {
    PROVE_CHECK(fm.size() == sm.size() && fm.empty() == sm.empty(), step);
    PROVE_CHECK(FlatVal::live == static_cast<int64_t>(fm.size()) && StdVal::live == FlatVal::live, step);

    size_t count = 0;
    for (auto const & kv : fm) {
        kv.second.assert_alive(step);
        auto it = sm.find(kv.first);
        PROVE_CHECK(it != sm.end(), step);
        it->second.assert_alive(step);
        PROVE_CHECK(it->second.id == kv.second.id && it->second.gen == kv.second.gen, step);
        ++count;
    }
    PROVE_CHECK(count == sm.size(), step);
    for (auto const & kv : sm) {
        auto it = fm.find(kv.first);
        PROVE_CHECK(it != fm.end(), step);
        it->second.assert_alive(step);
        PROVE_CHECK(it->second.id == kv.second.id && it->second.gen == kv.second.gen, step);
    }
}

template <typename FlatSet, typename StdSet>
void verify_set_bijection(FlatSet const & fs, StdSet const & ss, uint64_t step) {
    PROVE_CHECK(fs.size() == ss.size() && fs.empty() == ss.empty(), step);
    size_t count = 0;
    for (auto const & k : fs) { PROVE_CHECK(ss.find(k) != ss.end(), step); ++count; }
    PROVE_CHECK(count == ss.size(), step);
    for (auto const & k : ss) PROVE_CHECK(fs.contains(k) && fs.count(k) == 1, step);
}

template <typename Key, typename KeyGenFn, typename FlatHash, typename StdHash>
void run_lockstep_map_set_fuzz(
    char const * label, uint64_t num_ops, uint64_t seed,
    KeyGenFn && gen_key, FlatHash fh, StdHash sh, Stats & stats) {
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
                uint64_t v = rng();
                uint32_t g = static_cast<uint32_t>(op);
                auto r1 = fm.emplace(k, FlatVal(v, g));
                auto r2 = sm.emplace(k, StdVal(v, g));
                PROVE_CHECK(r1.second == r2.second, op);
                r1.first->second.assert_alive(op);
                PROVE_CHECK(r1.first->second.id == r2.first->second.id && r1.first->second.gen == r2.first->second.gen, op);
                auto s1 = fs.emplace(k);
                auto s2 = ss.emplace(k);
                PROVE_CHECK(s1.second == s2.second && *s1.first == *s2.first, op);
            } else if (act < 34) {
                uint64_t v = rng();
                uint32_t g = static_cast<uint32_t>(op);
                auto r1 = fm.try_emplace(k, v, g);
                auto r2 = sm.try_emplace(k, v, g);
                PROVE_CHECK(r1.second == r2.second && r1.first->second.id == r2.first->second.id, op);
                r1.first->second.assert_alive(op);
                PROVE_CHECK(fs.insert(k).second == ss.insert(k).second, op);
            } else if (act < 44) {
                uint64_t v = rng();
                uint32_t g = static_cast<uint32_t>(op);
                auto r1 = fm.insert_or_assign(k, FlatVal(v, g));
                auto r2 = sm.insert_or_assign(k, StdVal(v, g));
                PROVE_CHECK(r1.second == r2.second && r1.first->second.id == r2.first->second.id, op);
                r1.first->second.assert_alive(op);
            } else if (act < 50) {
                uint64_t v = rng();
                uint32_t g = static_cast<uint32_t>(op);
                FlatVal & fv = fm[k];
                StdVal & sv = sm[k];
                fv.assert_alive(op);
                PROVE_CHECK(fv.id == sv.id && fv.gen == sv.gen, op);
                fv = FlatVal(v, g);
                sv = StdVal(v, g);
            } else if (act < 72) {
                auto i1 = fm.find(k);
                auto i2 = sm.find(k);
                PROVE_CHECK((i1 == fm.end()) == (i2 == sm.end()), op);
                PROVE_CHECK(fm.contains(k) == (i2 != sm.end()) && fm.count(k) == sm.count(k), op);
                if (i1 != fm.end()) {
                    i1->second.assert_alive(op);
                    PROVE_CHECK(i1->second.id == i2->second.id && i1->second.gen == i2->second.gen, op);
                    PROVE_CHECK(fm.at(k).id == sm.at(k).id, op);
                } else {
                    bool threw = false;
                    try { (void)fm.at(k); } catch (std::out_of_range const &) { threw = true; }
                    PROVE_CHECK(threw, op);
                }
                PROVE_CHECK(fs.contains(k) == (ss.find(k) != ss.end()) && fs.count(k) == ss.count(k), op);
            } else if (act < 90) {
                PROVE_CHECK(fm.erase(k) == sm.erase(k) && fs.erase(k) == ss.erase(k), op);
            } else if (act < 94) {
                auto i1 = fm.find(k);
                auto i2 = sm.find(k);
                PROVE_CHECK((i1 == fm.end()) == (i2 == sm.end()), op);
                if (i1 != fm.end()) {
                    auto next = fm.erase(i1);
                    if (next != fm.end()) { next->second.assert_alive(op); PROVE_CHECK(sm.find(next->first) != sm.end(), op); }
                    sm.erase(i2);
                }
                auto si1 = fs.find(k);
                auto si2 = ss.find(k);
                PROVE_CHECK((si1 == fs.end()) == (si2 == ss.end()), op);
                if (si1 != fs.end()) {
                    auto snext = fs.erase(si1);
                    if (snext != fs.end()) PROVE_CHECK(ss.find(*snext) != ss.end(), op);
                    ss.erase(si2);
                }
            } else if (act < 96) {
                size_t target = static_cast<size_t>(rng() % 2048);
                fm.reserve(target);
                fs.reserve(target);
            } else if (act == 96) {
                size_t target = (rng() % 4 == 0) ? 0 : static_cast<size_t>(rng() % 1024);
                fm.rehash(target);
                fs.rehash(target);
            } else if (act == 97 && (op % 25 == 0)) {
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
                verify_map_bijection(fm, sm, op);
                verify_set_bijection(fs, ss, op);
                ++stats.full_scans;
            } else if (act == 99 && (op % 40 == 0)) {
                verify_map_bijection(fm, sm, op);
                verify_set_bijection(fs, ss, op);
                ++stats.full_scans;
                fm.clear(); sm.clear(); fs.clear(); ss.clear();
            }

            PROVE_CHECK(fm.size() == sm.size() && fs.size() == ss.size(), op);
            PROVE_CHECK(FlatVal::live == static_cast<int64_t>(fm.size()) && StdVal::live == FlatVal::live, op);
        }

        verify_map_bijection(fm, sm, num_ops);
        verify_set_bijection(fs, ss, num_ops);
        ++stats.full_scans;
    }

    PROVE_CHECK(FlatVal::live == 0 && StdVal::live == 0, num_ops);
    PROVE_CHECK(FlatVal::total_ctors == FlatVal::total_dtors && StdVal::total_ctors == StdVal::total_dtors, num_ops);
    stats.total_ops += num_ops;
    ++stats.phases_passed;
    std::printf("  [PASS] %-44s ops=%7" PRIu64 "  peak_live=%5" PRId64 "  leaks=0\n",
                label, num_ops, FlatVal::peak_live);
}

void verify_unfinalize_bijection() {
    std::mt19937_64 rng(0x123456789ABCDEF0ULL);
    for (int i = 0; i < 10000; ++i) {
        uint64_t x = rng();
        PROVE_CHECK(lean::flat_hash_detail::finalize_hash(unfinalize_hash(x)) == x, i);
    }
    for (uint8_t tag = 0; tag < 128; ++tag) {
        uint64_t fin = lean::flat_hash_detail::finalize_hash(make_hash_with_h1_h2(0x12345ULL, tag));
        PROVE_CHECK(lean::flat_hash_detail::h2_tag(fin) == static_cast<int8_t>(tag), tag);
        PROVE_CHECK((lean::flat_hash_detail::h1_index(fin) & 0xFFFFFu) == 0x12345ULL, tag);
    }
    std::printf("  [PASS] %-44s verified 10000 random + 128 H2 round-trips\n",
                "finalize_hash bijection & H1/H2 targeting");
}

void run_sharecommon_lockstep(uint64_t num_ops, uint64_t seed, Stats & stats) {
    static_assert(!lean::flat_hash_detail::kBypassPtrHash<void *, ShareSetHash, ShareSetEq>,
                  "custom hash/eq must not trigger raw pointer bypass");
    static_assert(lean::flat_hash_detail::kBypassPtrHash<void *, std::hash<void *>, std::equal_to<void *>>,
                  "default pointer map must use pointer bypass");

    std::vector<MockObj> arena(4096);
    for (size_t i = 0; i < arena.size(); ++i) {
        uint32_t cls = static_cast<uint32_t>(i % 128);
        arena[i] = MockObj{cls % 4, cls % 16, cls * 1000003ULL, (cls ^ 0x5Au) * 999983ULL};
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
            PROVE_CHECK(fr.second == sr.second && *fr.first == *sr.first && eq(*fr.first, p), op);
            auto fm_r = fmap.insert_or_assign(p, *fr.first);
            auto sm_r = smap.insert_or_assign(p, *sr.first);
            PROVE_CHECK(fm_r.second == sm_r.second && fm_r.first->second == sm_r.first->second, op);
        } else if (act < 75) {
            auto fi = fset.find(p);
            auto si = sset.find(p);
            PROVE_CHECK((fi == fset.end()) == (si == sset.end()), op);
            if (fi != fset.end()) PROVE_CHECK(*fi == *si && eq(*fi, p), op);
            auto fmi = fmap.find(p);
            auto smi = smap.find(p);
            PROVE_CHECK((fmi == fmap.end()) == (smi == smap.end()), op);
            if (fmi != fmap.end()) PROVE_CHECK(fmi->second == smi->second, op);
        } else if (act < 95) {
            PROVE_CHECK(fset.erase(p) == sset.erase(p) && fmap.erase(p) == smap.erase(p), op);
        } else if (act < 98) {
            for (void * x : fset) { auto it = sset.find(x); PROVE_CHECK(it != sset.end() && *it == x, op); }
            for (auto const & kv : fmap) { auto it = smap.find(kv.first); PROVE_CHECK(it != smap.end() && it->second == kv.second, op); }
            ++stats.full_scans;
        } else if (op % 50 == 0) {
            fset.clear(); sset.clear(); fmap.clear(); smap.clear();
        }
        PROVE_CHECK(fset.size() == sset.size() && fmap.size() == smap.size(), op);
    }

    stats.total_ops += num_ops;
    ++stats.phases_passed;
    std::printf("  [PASS] %-44s ops=%7" PRIu64 "  canonical_ptr_parity=100%%\n",
                "sharecommon void* (custom set_hash/set_eq)", num_ops);
}

void run_nontrivial_key_val_lockstep(uint64_t num_ops, uint64_t seed, Stats & stats) {
    FlatVal::reset();
    StdVal::reset();
    PROVE_CHECK(FlatKey::live == 0 && StdKey::live == 0, 0);

    std::mt19937_64 rng(seed);
    {
        lean::flat_hash_map<FlatKey, FlatVal, TrackedObjHash<FlatKey>> fm;
        std::unordered_map<StdKey, StdVal, TrackedObjHash<StdKey>> sm;

        for (uint64_t op = 1; op <= num_ops; ++op) {
            uint64_t act = rng() % 100, kid = rng() % 1024;
            if (act < 35) {
                uint64_t v = rng();
                uint32_t g = static_cast<uint32_t>(op);
                auto r1 = fm.emplace(FlatKey(kid), FlatVal(v, g));
                auto r2 = sm.emplace(StdKey(kid), StdVal(v, g));
                PROVE_CHECK(r1.second == r2.second && r1.first->second.id == r2.first->second.id, op);
            } else if (act < 50) {
                uint64_t v = rng();
                uint32_t g = static_cast<uint32_t>(op);
                auto r1 = fm.insert_or_assign(FlatKey(kid), FlatVal(v, g));
                auto r2 = sm.insert_or_assign(StdKey(kid), StdVal(v, g));
                PROVE_CHECK(r1.second == r2.second && r1.first->second.id == r2.first->second.id, op);
            } else if (act < 75) {
                auto i1 = fm.find(FlatKey(kid));
                auto i2 = sm.find(StdKey(kid));
                PROVE_CHECK((i1 == fm.end()) == (i2 == sm.end()), op);
                if (i1 != fm.end()) PROVE_CHECK(i1->first.id == i2->first.id && i1->second.id == i2->second.id, op);
            } else if (act < 94) {
                PROVE_CHECK(fm.erase(FlatKey(kid)) == sm.erase(StdKey(kid)), op);
            } else if (act < 97 && !fm.empty()) {
                auto existing = fm.begin();
                uint64_t new_kid = 1000000ULL + op, exp_id = existing->second.id;
                uint32_t exp_gen = existing->second.gen;
                auto r1 = fm.emplace(FlatKey(new_kid), existing->second);
                auto r2 = sm.emplace(StdKey(new_kid), StdVal(exp_id, exp_gen));
                PROVE_CHECK(r1.second && r2.second && r1.first->second.id == exp_id, op);
            } else if (op % 30 == 0) {
                auto cp = fm;
                PROVE_CHECK(FlatKey::live == static_cast<int64_t>(fm.size() * 2) && FlatVal::live == FlatKey::live, op);
                fm = std::move(cp);
                fm.clear(); sm.clear();
            }
            PROVE_CHECK(fm.size() == sm.size(), op);
            PROVE_CHECK(FlatKey::live == static_cast<int64_t>(fm.size()) && StdKey::live == FlatKey::live, op);
            PROVE_CHECK(FlatVal::live == static_cast<int64_t>(fm.size()) && StdVal::live == FlatVal::live, op);
        }
    }
    PROVE_CHECK(FlatKey::live == 0 && StdKey::live == 0 && FlatVal::live == 0 && StdVal::live == 0, num_ops);
    stats.total_ops += num_ops;
    ++stats.phases_passed;
    std::printf("  [PASS] %-44s ops=%7" PRIu64 "  peak_live=%5" PRId64 "  key+val_leaks=0\n",
                "RAII TrackedKey -> TrackedVal (expr_map)", num_ops, FlatVal::peak_live);
}

void run_exception_rollback_suite(Stats & stats) {
    ThrowingVal::live = 0;
    ThrowingVal::fail_countdown = 0;
    ThrowingHash<uint64_t>::fail_countdown = 0;
    FlatVal::reset();
    uint64_t ops = 0;

    {
        lean::flat_hash_map<uint64_t, ThrowingVal> fm;
        std::unordered_map<uint64_t, uint64_t> sm;
        for (uint64_t i = 0; i < 13; ++i) { ++ops; fm.try_emplace(i, i * 100); sm.emplace(i, i * 100); }
        PROVE_CHECK(fm.capacity() == 15 && fm.size() == 13 && ThrowingVal::live == 13, ops);

        for (int fail_at = 1; fail_at <= 13; ++fail_at) {
            ++ops;
            ThrowingVal::fail_countdown = fail_at;
            bool threw = false;
            try {
                if (fail_at == 1) fm.try_emplace(999, 99900ULL);
                else fm.rehash(64);
            } catch (std::runtime_error const &) { threw = true; }
            ThrowingVal::fail_countdown = 0;
            PROVE_CHECK(threw && fm.capacity() == 15 && fm.size() == 13 && ThrowingVal::live == 13, ops);
            for (auto const & kv : sm) PROVE_CHECK(fm.find(kv.first)->second.val == kv.second, ops);
        }

        lean::flat_hash_map<uint64_t, FlatVal, ThrowingHash<uint64_t>> fh;
        for (uint64_t i = 0; i < 13; ++i) { ++ops; fh.emplace(i, FlatVal(i * 7 + 1, static_cast<uint32_t>(i))); }
        for (int fail_at = 1; fail_at <= 13; ++fail_at) {
            ++ops;
            ThrowingHash<uint64_t>::fail_countdown = fail_at;
            bool threw = false;
            try { fh.rehash(64); } catch (std::runtime_error const &) { threw = true; }
            ThrowingHash<uint64_t>::fail_countdown = 0;
            PROVE_CHECK(threw && fh.capacity() == 15 && fh.size() == 13 && FlatVal::live == 13, ops);
            for (uint64_t i = 0; i < 13; ++i) {
                auto it = fh.find(i);
                PROVE_CHECK(it != fh.end(), ops);
                it->second.assert_alive(ops);
                PROVE_CHECK(it->second.id == i * 7 + 1, ops);
            }
        }
    }
    PROVE_CHECK(ThrowingVal::live == 0 && FlatVal::live == 0, ops);
    stats.total_ops += ops;
    ++stats.phases_passed;
    std::printf("  [PASS] %-44s ops=%7" PRIu64 "  strong rollback across 26 injected throws\n",
                "Exception-safety rollback", ops);
}

void run_pathological_adversarial_suite(uint64_t scale_ops, uint64_t seed, Stats & stats) {
    // 100%-collision deterministic torture (cap >= 1023 + tombstone-purge waves + iterator drain)
    {
        FlatVal::reset();
        StdVal::reset();
        lean::flat_hash_map<uint64_t, FlatVal, ConstantDeadbeefHash> fm;
        std::unordered_map<uint64_t, StdVal> sm;
        lean::flat_hash_set<uint64_t, ConstantDeadbeefHash> fs;
        std::unordered_set<uint64_t> ss;
        uint64_t ops = 0;

        for (uint64_t k = 0; k < 900; ++k) {
            ++ops;
            PROVE_CHECK(fm.emplace(k, FlatVal(k * 131 + 7, static_cast<uint32_t>(k))).second, ops);
            PROVE_CHECK(sm.emplace(k, StdVal(k * 131 + 7, static_cast<uint32_t>(k))).second, ops);
            PROVE_CHECK(fs.insert(k).second && ss.insert(k).second, ops);
            PROVE_CHECK(FlatVal::live == static_cast<int64_t>(fm.size()), ops);
        }
        PROVE_CHECK(fm.capacity() >= 1023, ops);
        verify_map_bijection(fm, sm, ops);
        verify_set_bijection(fs, ss, ops);

        for (uint64_t k = 0; k < 900; ++k) {
            if ((k % 6) != 0) {
                ++ops;
                PROVE_CHECK(fm.erase(k) == 1 && sm.erase(k) == 1 && fs.erase(k) == 1 && ss.erase(k) == 1, ops);
            }
        }
        verify_map_bijection(fm, sm, ops);
        verify_set_bijection(fs, ss, ops);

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
                PROVE_CHECK(fm.erase(k) == 1 && sm.erase(k) == 1 && fs.erase(k) == 1 && ss.erase(k) == 1, ops);
            }
            for (uint64_t k = 0; k < 900; k += 6) {
                ++ops;
                auto it = fm.find(k);
                PROVE_CHECK(it != fm.end() && it->second.id == k * 131 + 7 && fs.contains(k), ops);
            }
        }
        for (auto it = fm.begin(); it != fm.end();) {
            ++ops;
            uint64_t k = it->first;
            it = fm.erase(it);
            PROVE_CHECK(sm.erase(k) == 1 && FlatVal::live == static_cast<int64_t>(fm.size()), ops);
        }
        PROVE_CHECK(fm.empty() && sm.empty() && FlatVal::live == 0, ops);
        stats.total_ops += ops;
        ++stats.phases_passed;
        std::printf("  [PASS] %-44s ops=%7" PRIu64 "  100%%-collision cap>=1023 + tombstone churn\n",
                    "Constant-hash 0xdeadbeef deterministic", ops);
    }

    auto mod_gen = [](uint64_t m) { return [m](std::mt19937_64 & r) { return r() % m; }; };
    run_lockstep_map_set_fuzz<uint64_t>("Constant-hash 0xdeadbeef lockstep fuzz", scale_ops / 2, seed ^ 0x1111ULL,
                                        mod_gen(256), ConstantDeadbeefHash{}, std::hash<uint64_t>{}, stats);
    run_lockstep_map_set_fuzz<uint64_t>("Pre-finalizer identical low-7-bit H2", scale_ops / 2, seed ^ 0x2222ULL,
                                        mod_gen(1024), PreFinalizerLow7ConstHash{}, std::hash<uint64_t>{}, stats);
    for (uint8_t tag : {uint8_t(0x00), uint8_t(0x7F)}) {
        char buf[64];
        std::snprintf(buf, sizeof(buf), "Post-finalizer identical H2=0x%02X", tag);
        run_lockstep_map_set_fuzz<uint64_t>(buf, scale_ops / 2, seed ^ (0x3300ULL + tag),
                                            mod_gen(1024), PostFinalizerIdenticalH2Hash(tag), std::hash<uint64_t>{}, stats);
    }
    run_lockstep_map_set_fuzz<uint64_t>("Post-finalizer identical H1 (bucket 0)", scale_ops / 2, seed ^ 0x4444ULL,
                                        mod_gen(384), PostFinalizerIdenticalH1Hash(0, 255, false), std::hash<uint64_t>{}, stats);
    run_lockstep_map_set_fuzz<uint64_t>("Post-finalizer identical H1 (wrap cap-1)", scale_ops / 2, seed ^ 0x5555ULL,
                                        mod_gen(384), PostFinalizerIdenticalH1Hash(63, 63, false), std::hash<uint64_t>{}, stats);
    run_lockstep_map_set_fuzz<uint64_t>("Post-finalizer identical H1+H2 (wrap)", scale_ops / 2, seed ^ 0x6666ULL,
                                        mod_gen(256), PostFinalizerIdenticalH1Hash(60, 63, true), std::hash<uint64_t>{}, stats);
    run_lockstep_map_set_fuzz<uint64_t>("Pre-finalizer identical H1 (low 12b)", scale_ops / 2, seed ^ 0x7777ULL,
                                        mod_gen(1024), PreFinalizerIdenticalH1Hash{}, std::hash<uint64_t>{}, stats);

    // Exact capacity-cliff & kSentinel wraparound boundary torture across caps 15/31/63/127 x 16 offsets.
    {
        FlatVal::reset();
        StdVal::reset();
        uint64_t ops = 0;
        for (size_t cap : {size_t(15), size_t(31), size_t(63), size_t(127)}) {
            size_t ml = lean::flat_hash_detail::max_load(cap);
            for (size_t offset = 0; offset < 16; ++offset) {
                PostFinalizerIdenticalH1Hash h((cap + 1 - offset) & cap, cap, false);
                lean::flat_hash_map<uint64_t, FlatVal, PostFinalizerIdenticalH1Hash> fm(0, h);
                std::unordered_map<uint64_t, StdVal> sm;
                fm.reserve(ml);
                ++ops;
                PROVE_CHECK(fm.capacity() == cap, ops);
                for (size_t i = 0; i < ml; ++i) {
                    ++ops;
                    PROVE_CHECK(fm.emplace(i, FlatVal(i * 17 + offset)).second, ops);
                    PROVE_CHECK(sm.emplace(i, StdVal(i * 17 + offset)).second, ops);
                }
                PROVE_CHECK(fm.capacity() == cap && fm.size() == ml, ops);
                for (size_t i = 1; i + 1 < ml; i += 2) {
                    ++ops;
                    PROVE_CHECK(fm.erase(i) == 1 && sm.erase(i) == 1, ops);
                }
                verify_map_bijection(fm, sm, ops);
                for (size_t i = 0; i < ml + 5; ++i) {
                    ++ops;
                    uint64_t k = 10000 + i;
                    PROVE_CHECK(fm.emplace(k, FlatVal(k * 3)).second && sm.emplace(k, StdVal(k * 3)).second, ops);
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
    constexpr uint64_t kMaxBaseOps = 400000ULL;
    constexpr double kMaxScale = 1e9;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--seed") == 0) {
            if (i + 1 >= argc || argv[i + 1][0] == '\0') {
                std::fprintf(stderr, "ERROR: --seed requires a non-empty integer argument\n");
                return 2;
            }
            char const * raw = argv[++i];
            errno = 0;
            char * end = nullptr;
            unsigned long long parsed = std::strtoull(raw, &end, 0);
            if (errno == ERANGE || end == raw || *end != '\0') {
                std::fprintf(stderr, "ERROR: invalid --seed argument: %s\n", raw);
                return 2;
            }
            seed = static_cast<uint64_t>(parsed);
        } else if (std::strcmp(argv[i], "--scale") == 0) {
            if (i + 1 >= argc || argv[i + 1][0] == '\0') {
                std::fprintf(stderr, "ERROR: --scale requires a positive finite number\n");
                return 2;
            }
            char const * raw = argv[++i];
            errno = 0;
            char * end = nullptr;
            double parsed = std::strtod(raw, &end);
            if (errno == ERANGE || end == raw || *end != '\0' || !std::isfinite(parsed) ||
                !(parsed > 0.0) || parsed > kMaxScale ||
                static_cast<double>(kMaxBaseOps) * parsed > static_cast<double>(std::numeric_limits<uint64_t>::max() / 16ULL)) {
                std::fprintf(stderr, "ERROR: invalid --scale argument (must be finite in (0, %.0e]): %s\n", kMaxScale, raw);
                return 2;
            }
            scale = parsed;
        } else {
            std::fprintf(stderr, "ERROR: unknown argument: %s\n", argv[i]);
            return 2;
        }
    }

#if LEAN_FLAT_HASH_SSE2
    char const * simd_mode = "SSE2 (16-way x86_64)";
#elif LEAN_FLAT_HASH_NEON
    char const * simd_mode = "NEON (16-way aarch64)";
#else
    char const * simd_mode = "SCALAR (LEAN_FLAT_HASH_FORCE_SCALAR)";
#endif

    std::printf("Differential Lockstep Prover [%s] seed=0x%016" PRIx64 " scale=%.2f\n", simd_mode, seed, scale);
    auto t0 = std::chrono::steady_clock::now();
    Stats stats{};
    auto scaled = [scale](uint64_t n) -> uint64_t {
        double prod = static_cast<double>(n) * scale;
        if (!(prod >= 1000.0)) return 1000ULL;
        return static_cast<uint64_t>(prod);
    };

    verify_unfinalize_bijection();
    run_lockstep_map_set_fuzz<uint64_t>("uint64_t map+set lockstep", scaled(400000), seed ^ 0xA001ULL,
        [](std::mt19937_64 & r) { return r() % 4096; },
        lean::flat_hash_detail::default_hash<uint64_t>{}, std::hash<uint64_t>{}, stats);

    std::vector<uint64_t> ptr_arena(2048);
    run_lockstep_map_set_fuzz<std::pair<void *, uint32_t>>("pair<void*,uint32_t> (replace_rec)", scaled(250000), seed ^ 0xA002ULL,
        [&](std::mt19937_64 & r) {
            uint32_t db = (r() % 20 == 0) ? std::numeric_limits<uint32_t>::max() : static_cast<uint32_t>(r() % 16);
            return std::make_pair(static_cast<void *>(&ptr_arena[r() % 512]), db);
        }, PairPtrU32Hash{}, PairPtrU32Hash{}, stats);

    run_lockstep_map_set_fuzz<std::pair<void *, void *>>("pair<void*,void*> (expr_eq_fn)", scaled(250000), seed ^ 0xA003ULL,
        [&](std::mt19937_64 & r) {
            return std::make_pair(static_cast<void *>(&ptr_arena[r() % 128]), static_cast<void *>(&ptr_arena[r() % 128]));
        }, PairPtrPtrHash{}, PairPtrPtrHash{}, stats);

    run_lockstep_map_set_fuzz<void *>("void* pointer-bypass (replace_fn)", scaled(200000), seed ^ 0xA004ULL,
        [&](std::mt19937_64 & r) -> void * {
            uint64_t idx = r() % ptr_arena.size();
            return idx == 0 ? nullptr : static_cast<void *>(&ptr_arena[idx]);
        }, std::hash<void *>{}, std::hash<void *>{}, stats);

    run_sharecommon_lockstep(scaled(200000), seed ^ 0xA005ULL, stats);
    run_nontrivial_key_val_lockstep(scaled(150000), seed ^ 0xA006ULL, stats);
    run_exception_rollback_suite(stats);
    run_pathological_adversarial_suite(scaled(60000), seed ^ 0xA007ULL, stats);

    double elapsed_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("PROVED 100.00%% LOCKSTEP EQUIVALENCE [%s]: ops=%" PRIu64 " scans=%" PRIu64
                " phases=%" PRIu64 " live=(%" PRId64 ",%" PRId64 ",%" PRId64 ",%" PRId64 ") %.3fs\n",
                simd_mode, stats.total_ops, stats.full_scans, stats.phases_passed,
                FlatVal::live, StdVal::live, FlatKey::live, StdKey::live, elapsed_s);
    return 0;
}
