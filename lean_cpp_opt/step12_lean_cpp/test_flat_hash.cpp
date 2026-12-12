#include "flat_hash_test_common.h"

#include <algorithm>
#include <chrono>
#include <cstring>
#include <limits>
#include <random>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

using namespace fh_test;

struct RefTag {};
using RefObj = TrackedObj<RefTag>;

struct ConstantZeroHash {
    unsigned operator()(uint64_t) const noexcept { return 0u; }
};

struct Low32Hash {
    unsigned operator()(uint64_t k) const noexcept { return static_cast<unsigned>(k); }
};

template <typename T>
struct DummyAllocator {};

void test_empty_and_basic() {
    lean::flat_hash_map<int, int> m;
    CHECK(m.empty() && m.size() == 0 && m.capacity() == 0);
    CHECK(m.begin() == m.end() && m.cbegin() == m.cend());
    CHECK(m.find(42) == m.end() && m.count(42) == 0 && !m.contains(42) && m.erase(42) == 0);
    m.clear();
    CHECK(m.capacity() == 0);

    lean::flat_hash_map<int, int> m2(m);
    lean::flat_hash_map<int, int> m3(std::move(m2));
    CHECK(m3.capacity() == 0 && m3.empty());

    lean::flat_hash_map<int, int> init_m = {{1, 10}, {2, 20}, {3, 30}};
    CHECK(init_m.size() == 3 && init_m.at(2) == 20);
    bool threw = false;
    try { (void)init_m.at(999); } catch (std::out_of_range const &) { threw = true; }
    CHECK(threw);
    init_m[4] = 40;
    CHECK(init_m[4] == 40);
    auto r1 = init_m.insert_or_assign(4, 44);
    auto r2 = init_m.insert_or_assign(5, 55);
    CHECK(!r1.second && r1.first->second == 44 && r2.second && r2.first->second == 55);

    lean::flat_hash_set<int> s;
    CHECK(s.empty() && s.capacity() == 0 && s.begin() == s.end() && s.find(1) == s.end() && s.erase(1) == 0);
    auto sr = s.insert(7);
    CHECK(sr.second && *sr.first == 7 && !s.insert(7).second);
    CHECK(s.contains(7) && s.count(7) == 1 && s.erase(7) == 1 && s.empty());
}

// Growth and tombstone rebuild must construct the new slot before freeing old storage
// so references into `*this` passed as insertion arguments remain valid.
void test_self_aliasing_growth() {
    lean::flat_hash_map<int, std::string> m;
    for (int i = 0; i < 13; ++i) m.emplace(i, "payload-long-string-exceeding-sso-" + std::to_string(i));
    CHECK(m.capacity() == 15 && m.size() == 13);

    auto r1 = m.emplace(100, m.at(0));
    CHECK(r1.second && m.capacity() == 31 && r1.first->second == "payload-long-string-exceeding-sso-0");

    for (int i = 13; i < 27; ++i) m.emplace(i, "payload-long-string-exceeding-sso-" + std::to_string(i));
    CHECK(m.capacity() == 31 && m.size() == 28);
    auto r2 = m.try_emplace(101, m.at(100));
    CHECK(r2.second && m.capacity() == 63 && r2.first->second == "payload-long-string-exceeding-sso-0");

    lean::flat_hash_map<std::string, std::string> ms;
    for (int i = 0; i < 13; ++i) {
        ms.emplace("key-long-string-exceeding-sso-" + std::to_string(i),
                   "next-key-long-string-exceeding-sso-" + std::to_string(i));
    }
    CHECK(ms.capacity() == 15);
    std::string const & missing_key_ref = ms.at("key-long-string-exceeding-sso-0");
    ms[missing_key_ref] = "inserted-via-self-ref-key";
    CHECK(ms.capacity() == 31 && ms.at("next-key-long-string-exceeding-sso-0") == "inserted-via-self-ref-key");

    lean::flat_hash_map<int, std::string, ConstantZeroHash> mt;
    for (int i = 0; i < 13; ++i) mt.emplace(i, "tombstone-long-string-value-" + std::to_string(i));
    for (int i = 0; i < 10; ++i) CHECK(mt.erase(i) == 1);
    for (int k = 1000; k < 1020; ++k) {
        auto r = mt.emplace(k, mt.at(12));
        CHECK(r.second && r.first->second == "tombstone-long-string-value-12");
    }
}

void test_capacity_overflow_and_exact_reserve() {
    lean::flat_hash_map<uint64_t, uint64_t> m;
    for (size_t bad : {std::numeric_limits<size_t>::max(),
                       std::numeric_limits<size_t>::max() / 2,
                       std::numeric_limits<size_t>::max() / 8}) {
        bool threw_res = false, threw_ctor = false;
        try { m.reserve(bad); } catch (std::length_error const &) { threw_res = true; }
        CHECK(threw_res && m.empty() && m.capacity() == 0);
        try { lean::flat_hash_map<uint64_t, uint64_t> mc(bad); (void)mc; }
        catch (std::length_error const &) { threw_ctor = true; }
        CHECK(threw_ctor);
    }

    // reserve(28) selects cap == 31 (max_load(31) == 28) with zero rehash through 28 inserts.
    lean::flat_hash_map<int, int> mr;
    mr.reserve(28);
    CHECK(mr.capacity() == 31);
    for (int i = 0; i < 28; ++i) mr.emplace(i, i * 2);
    CHECK(mr.capacity() == 31 && mr.size() == 28);

    // Terminating-group tombstone reuse when EMPTY precedes kDeleted in the same 16-byte group
    // at cap == 31 with growth_left == 0: must reuse kDeleted without rehashing.
    struct IdentityHash { size_t operator()(uint64_t k) const noexcept { return k; } };
    std::vector<uint64_t> zero_keys;
    uint64_t probe28_key = 0;
    bool found28 = false;
    for (uint64_t x = 1; zero_keys.size() < 28 || !found28; ++x) {
        uint64_t h = lean::flat_hash_detail::finalize_hash(x);
        if ((h & 31u) == 0u && zero_keys.size() < 28) zero_keys.push_back(x);
        else if ((h & 31u) == 28u && !found28) { probe28_key = x; found28 = true; }
    }
    lean::flat_hash_map<uint64_t, uint64_t, IdentityHash> mt;
    mt.reserve(28);
    for (uint64_t k : zero_keys) mt.emplace(k, k * 3);
    CHECK(mt.capacity() == 31 && mt.size() == 28 && mt.erase(zero_keys[1]) == 1);
    uint64_t const * stable_ptr = &mt.at(zero_keys[0]);
    auto res = mt.emplace(probe28_key, 123456ULL);
    CHECK(res.second && res.first->second == 123456ULL);
    CHECK(mt.capacity() == 31 && mt.size() == 28 && &mt.at(zero_keys[0]) == stable_ptr);
}

void test_throwing_hasher_rollback() {
    RefObj::reset();
    ThrowingHash<int>::fail_countdown = 0;
    ThrowingHash<RefObj>::fail_countdown = 0;

    {
        lean::flat_hash_map<int, RefObj, ThrowingHash<int>> fm;
        for (int i = 0; i < 13; ++i) fm.emplace(i, RefObj(static_cast<uint64_t>(i + 100)));
        int64_t live_before = RefObj::live;

        ThrowingHash<int>::fail_countdown = 6;
        bool threw = false;
        try { fm.rehash(64); } catch (std::runtime_error const &) { threw = true; }
        ThrowingHash<int>::fail_countdown = 0;
        CHECK(threw && fm.capacity() == 15 && fm.size() == 13 && RefObj::live == live_before);
        for (int i = 0; i < 13; ++i) {
            auto it = fm.find(i);
            CHECK(it != fm.end() && !it->second.moved_from && it->second.id == static_cast<uint64_t>(i + 100));
        }

        lean::flat_hash_set<RefObj, ThrowingHash<RefObj>> fs;
        for (uint64_t i = 1; i <= 13; ++i) fs.insert(RefObj(i));
        int64_t set_live = RefObj::live;
        ThrowingHash<RefObj>::fail_countdown = 6;
        threw = false;
        try { fs.rehash(64); } catch (std::runtime_error const &) { threw = true; }
        ThrowingHash<RefObj>::fail_countdown = 0;
        CHECK(threw && fs.capacity() == 15 && fs.size() == 13 && RefObj::live == set_live);
        for (auto const & k : fs) CHECK(!k.moved_from);
        for (uint64_t i = 1; i <= 13; ++i) CHECK(fs.contains(RefObj(i)));

        struct MoveMarksVal {
            int v;
            explicit MoveMarksVal(int x = 0) noexcept : v(x) {}
            MoveMarksVal(MoveMarksVal const &) noexcept = default;
            MoveMarksVal(MoveMarksVal && o) noexcept : v(o.v) { o.v = -1; }
            MoveMarksVal & operator=(MoveMarksVal const &) noexcept = default;
            MoveMarksVal & operator=(MoveMarksVal && o) noexcept {
                if (this != &o) { v = o.v; o.v = -1; }
                return *this;
            }
        };
        lean::flat_hash_map<int, MoveMarksVal, ThrowingHash<int>> mv;
        for (int i = 0; i < 13; ++i) mv.try_emplace(i, i);
        auto & lval_ref = mv.at(0);
        ThrowingHash<int>::fail_countdown = 2;
        threw = false;
        try { mv.try_emplace(13, lval_ref); } catch (std::runtime_error const &) { threw = true; }
        ThrowingHash<int>::fail_countdown = 0;
        CHECK(threw && mv.size() == 13 && mv.capacity() == 15 && mv.at(0).v == 0);

        auto & moved_ref = mv.at(0);
        ThrowingHash<int>::fail_countdown = 2;
        threw = false;
        try { mv.try_emplace(13, std::move(moved_ref)); } catch (std::runtime_error const &) { threw = true; }
        ThrowingHash<int>::fail_countdown = 0;
        CHECK(threw && mv.size() == 13 && mv.capacity() == 15 && mv.at(0).v == -1);
    }
    CHECK(RefObj::live == 0);
}

void test_overloaded_addressof_key() {
    static int addr_calls = 0;
    static int live_keys = 0;
    struct OverloadedAddrKey {
        int v;
        explicit OverloadedAddrKey(int x = 0) noexcept : v(x) { ++live_keys; }
        OverloadedAddrKey(OverloadedAddrKey const & o) noexcept : v(o.v) { ++live_keys; }
        OverloadedAddrKey(OverloadedAddrKey && o) noexcept : v(o.v) { ++live_keys; }
        OverloadedAddrKey & operator=(OverloadedAddrKey const &) noexcept = default;
        OverloadedAddrKey & operator=(OverloadedAddrKey &&) noexcept = default;
        ~OverloadedAddrKey() noexcept { --live_keys; }
        bool operator==(OverloadedAddrKey const & o) const noexcept { return v == o.v; }
        OverloadedAddrKey * operator&() noexcept { ++addr_calls; return nullptr; }
        OverloadedAddrKey const * operator&() const noexcept { ++addr_calls; return nullptr; }
    };
    struct OverloadedAddrHash {
        size_t operator()(OverloadedAddrKey const & k) const noexcept {
            return static_cast<size_t>(static_cast<uint32_t>(k.v) * 2654435761u);
        }
    };

    addr_calls = 0;
    live_keys = 0;
    {
        lean::flat_hash_set<OverloadedAddrKey, OverloadedAddrHash> s;
        for (int i = 0; i < 64; ++i) {
            auto r = s.insert(OverloadedAddrKey(i));
            CHECK(r.second && r.first->v == i);
        }
        CHECK(!s.insert(OverloadedAddrKey(3)).second && s.contains(OverloadedAddrKey(3)));
        auto s_copy = s;
        CHECK(s_copy.size() == 64 && s_copy.erase(OverloadedAddrKey(7)) == 1);
        s_copy.rehash(128);
        for (auto it = s_copy.begin(); it != s_copy.end();) {
            if ((it->v & 1) == 0) it = s_copy.erase(it);
            else ++it;
        }
        s_copy.clear();

        lean::flat_hash_map<OverloadedAddrKey, OverloadedAddrKey, OverloadedAddrHash> m;
        for (int i = 0; i < 64; ++i) {
            auto r = m.try_emplace(OverloadedAddrKey(i), i * 10);
            CHECK(r.second && r.first->second.v == i * 10);
        }
        m[OverloadedAddrKey(65)] = OverloadedAddrKey(650);
        auto m_copy = m;
        CHECK(m_copy.at(OverloadedAddrKey(65)).v == 650 && m_copy.erase(OverloadedAddrKey(0)) == 1);
        m_copy.rehash(256);
        m_copy.clear();
    }
    CHECK(addr_calls == 0 && live_keys == 0);
}

void test_lean_sites_and_raii() {
    RefObj::reset();
    std::vector<MockObj> objs(512);
    for (uint32_t i = 0; i < 512; ++i) objs[i] = MockObj{i % 64, (i % 64) * 7919u, i % 64, 0};

    {
        lean::flat_hash_map<std::pair<MockObj *, unsigned>, RefObj, PairPtrU32Hash,
                            std::equal_to<std::pair<MockObj *, unsigned>>,
                            DummyAllocator<std::pair<std::pair<MockObj *, unsigned> const, RefObj>>>
            rec_cache;
        for (unsigned i = 0; i < 200; ++i) {
            auto res = rec_cache.emplace(std::make_pair(&objs[i], i % 7), RefObj(i + 1));
            CHECK(res.second && res.first->second.id == i + 1);
        }
        auto dup = rec_cache.insert(std::make_pair(std::make_pair(&objs[5], 5u), RefObj(9999)));
        CHECK(!dup.second && dup.first->second.id == 6);

        lean::flat_hash_map<MockObj *, RefObj, std::hash<MockObj *>, std::equal_to<MockObj *>,
                            DummyAllocator<std::pair<MockObj * const, RefObj>>>
            ptr_cache;
        for (unsigned i = 0; i < 300; ++i) CHECK(ptr_cache.insert(std::make_pair(&objs[i], RefObj(1000 + i))).second);
        for (unsigned i = 0; i < 300; ++i) CHECK(ptr_cache.find(&objs[i])->second.id == 1000 + i);
        ptr_cache.clear();
        CHECK(ptr_cache.empty() && ptr_cache.capacity() > 0);
        CHECK(ptr_cache.emplace(&objs[0], RefObj(777)).second && ptr_cache.find(&objs[0])->second.id == 777);

        lean::flat_hash_map<MockObj *, MockObj *> sc_map;
        lean::flat_hash_set<MockObj *, ShareSetHash, ShareSetEq> sc_set(0, ShareSetHash{}, ShareSetEq{});
        for (unsigned i = 0; i < 512; ++i) {
            auto ins = sc_set.insert(&objs[i]);
            sc_map.emplace(&objs[i], *ins.first);
        }
        size_t visited = 0;
        for (MockObj * p : sc_set) { CHECK(p != nullptr); ++visited; }
        CHECK(sc_set.size() == 64 && visited == 64 && sc_map.size() == 512);

        lean::flat_hash_set<std::pair<MockObj *, MockObj *>, PairPtrPtrHash> eqv;
        for (unsigned i = 0; i < 200; ++i) {
            CHECK(eqv.emplace(&objs[i], &objs[i + 1]).second);
            CHECK(!eqv.insert(std::make_pair(&objs[i], &objs[i + 1])).second);
        }
        CHECK(eqv.size() == 200);

        lean::flat_hash_map<RefObj, RefObj, TrackedObjHash<RefObj>> emap_e;
        lean::flat_hash_map<RefObj, unsigned, TrackedObjHash<RefObj>> emap_u;
        for (unsigned i = 1; i <= 150; ++i) {
            emap_e.emplace(RefObj(i), RefObj(i * 10));
            emap_u.emplace(RefObj(i), i * 3);
        }
        auto emap_copy = emap_e;
        lean::flat_hash_map<RefObj, RefObj, TrackedObjHash<RefObj>> emap_assign;
        emap_assign = emap_copy;
        auto * self_ptr = &emap_assign;
        emap_assign = *self_ptr;
        CHECK(emap_assign.size() == 150);
        for (unsigned i = 1; i <= 150; ++i) {
            CHECK(emap_assign.find(RefObj(i))->second.id == i * 10);
            CHECK(emap_u.find(RefObj(i))->second == i * 3);
        }

        lean::flat_hash_set<MockObj *> seen;
        for (unsigned i = 0; i < 256; ++i) CHECK(seen.insert(&objs[i]).second && !seen.insert(&objs[i]).second);
        CHECK(seen.size() == 256);

        lean::flat_hash_set<MockObj *, lean::ptr_hash<MockObj>> ph_set;
        lean::flat_hash_set<std::pair<MockObj *, MockObj *>, lean::ptr_pair_hash> pp_set;
        lean::flat_hash_set<std::pair<MockObj *, unsigned>, lean::ptr_u32_hash> pu_set;
        ph_set.insert(&objs[0]);
        pp_set.emplace(&objs[0], &objs[1]);
        pu_set.emplace(&objs[0], 42u);
        CHECK(ph_set.contains(&objs[0]) && pp_set.contains({&objs[0], &objs[1]}) && pu_set.contains({&objs[0], 42u}));
    }
    CHECK(RefObj::live == 0);
}

void test_exception_safety() {
    ThrowingVal::live = 0;
    ThrowingVal::fail_countdown = 0;

    {
        lean::flat_hash_map<int, ThrowingVal> m;
        for (int i = 0; i < 13; ++i) m.try_emplace(i, static_cast<uint64_t>(i * 10));
        CHECK(m.size() == 13 && ThrowingVal::live == 13);

        ThrowingVal::fail_countdown = 1;
        bool threw = false;
        try { m.try_emplace(100, 1000u); } catch (std::runtime_error const &) { threw = true; }
        CHECK(threw && m.size() == 13 && m.capacity() == 15 && !m.contains(100) && ThrowingVal::live == 13);

        ThrowingVal::fail_countdown = 5;
        threw = false;
        try { m.rehash(64); } catch (std::runtime_error const &) { threw = true; }
        CHECK(threw && m.size() == 13 && m.capacity() == 15 && ThrowingVal::live == 13);
        for (int i = 0; i < 13; ++i) CHECK(m.find(i)->second.val == static_cast<uint64_t>(i * 10));
    }
    CHECK(ThrowingVal::live == 0);
}

void test_adversarial_hashes_and_tombstones() {
    {
        lean::flat_hash_map<uint64_t, uint64_t, ConstantZeroHash> m;
        std::unordered_map<uint64_t, uint64_t> ref;
        for (uint64_t i = 0; i < 200; ++i) { m.emplace(i, i * 17); ref.emplace(i, i * 17); }
        for (uint64_t i = 0; i < 200; i += 2) { CHECK(m.erase(i) == 1); ref.erase(i); }
        for (uint64_t i = 0; i < 200; ++i) {
            auto it = m.find(i);
            CHECK((i % 2 == 0) ? (it == m.end()) : (it != m.end() && it->second == i * 17));
        }
        for (uint64_t i = 200; i < 350; ++i) { m.emplace(i, i * 17); ref.emplace(i, i * 17); }
        CHECK(m.size() == ref.size());
        for (auto const & kv : ref) CHECK(m.find(kv.first)->second == kv.second);
    }

    {
        lean::flat_hash_map<uint64_t, uint64_t, Low32Hash> m;
        for (uint64_t i = 0; i < 5000; ++i) m.emplace(i, i ^ 0x55555555ULL);
        CHECK(m.size() == 5000);
        for (uint64_t i = 0; i < 5000; ++i) CHECK(m.find(i)->second == (i ^ 0x55555555ULL));
    }

    {
        lean::flat_hash_map<uint64_t, uint64_t> m;
        std::unordered_map<uint64_t, uint64_t> ref;
        uint64_t next_key = 1;
        size_t max_cap_seen = 0;
        for (int round = 0; round < 50; ++round) {
            std::vector<uint64_t> batch;
            for (int i = 0; i < 300; ++i) {
                uint64_t k = next_key++;
                m.emplace(k, k * 3);
                ref.emplace(k, k * 3);
                batch.push_back(k);
            }
            if (round >= 2) max_cap_seen = std::max(max_cap_seen, m.capacity());
            for (size_t i = 0; i < 295; ++i) { CHECK(m.erase(batch[i]) == 1); ref.erase(batch[i]); }
        }
        CHECK(max_cap_seen <= 2047 && m.size() == ref.size());
        for (auto const & kv : ref) CHECK(m.find(kv.first)->second == kv.second);
    }

    {
        lean::flat_hash_map<int, int> m;
        for (int i = 0; i < 100; ++i) m.emplace(i, i * 2);
        size_t erased = 0;
        for (auto it = m.begin(); it != m.end();) {
            if ((it->first & 1) == 0) { it = m.erase(it); ++erased; } else { ++it; }
        }
        CHECK(erased == 50 && m.size() == 50);
        for (int i = 0; i < 100; ++i) CHECK(m.contains(i) == ((i & 1) == 1));
        for (auto it = m.begin(); it != m.end();) it = m.erase(it);
        CHECK(m.empty() && m.begin() == m.end());
    }
}

void test_differential_fuzz() {
    RefObj::reset();
    std::mt19937_64 rng(0xC0FFEE123456789ULL);

    {
        lean::flat_hash_map<uint64_t, RefObj> fm;
        std::unordered_map<uint64_t, uint64_t> om;
        lean::flat_hash_set<uint64_t> fs;
        std::unordered_set<uint64_t> os;

        for (int op = 0; op < 200000; ++op) {
            uint64_t action = rng() % 100, key = rng() % 2048;
            if (action < 35) {
                uint64_t val = rng();
                auto r1 = fm.emplace(key, RefObj(val));
                auto r2 = om.emplace(key, val);
                CHECK(r1.second == r2.second && r1.first->second.id == r2.first->second);
                CHECK(fs.insert(key).second == os.insert(key).second);
            } else if (action < 45) {
                uint64_t val = rng();
                auto r1 = fm.insert_or_assign(key, RefObj(val));
                auto r2 = om.insert_or_assign(key, val);
                CHECK(r1.second == r2.second && r1.first->second.id == r2.first->second);
            } else if (action < 70) {
                auto i1 = fm.find(key);
                auto i2 = om.find(key);
                CHECK((i1 == fm.end()) == (i2 == om.end()));
                if (i1 != fm.end()) CHECK(i1->second.id == i2->second);
                CHECK(fs.contains(key) == (os.find(key) != os.end()));
            } else if (action < 92) {
                CHECK(fm.erase(key) == om.erase(key) && fs.erase(key) == os.erase(key));
            } else if (action < 95) {
                if (auto i1 = fm.find(key); i1 != fm.end()) {
                    (void)fm.erase(i1);
                    CHECK(om.erase(key) == 1);
                }
            } else if (action < 97) {
                fm.reserve(rng() % 512);
            } else if (action == 97 && (op % 10) == 0) {
                auto copy = fm;
                fm = std::move(copy);
            } else if (action >= 98) {
                size_t seen = 0, sseen = 0;
                for (auto const & kv : fm) { CHECK(om.at(kv.first) == kv.second.id); ++seen; }
                for (uint64_t k : fs) { CHECK(os.count(k) == 1); ++sseen; }
                CHECK(seen == om.size() && sseen == os.size());
                fm.clear(); om.clear(); fs.clear(); os.clear();
            }
            CHECK(fm.size() == om.size() && fs.size() == os.size());
        }
    }
    CHECK(RefObj::live == 0);
}

template <typename Map, typename KeyFn>
double bench_map(int rounds, std::vector<size_t> const & seq, KeyFn && key_at, uint64_t & sink) {
    auto t0 = std::chrono::steady_clock::now();
    for (int r = 0; r < rounds; ++r) {
        Map m;
        for (size_t idx : seq) {
            auto const & k = key_at(idx);
            auto it = m.find(k);
            if (it == m.end()) m.emplace(k, idx + 1);
            else sink += it->second;
        }
    }
    return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
}

void run_benchmark() {
    constexpr int kRounds = 400, kNodes = 4096;
    std::vector<MockObj> arena(kNodes);
    std::mt19937_64 rng(42);
    std::vector<std::pair<MockObj *, unsigned>> keys;
    keys.reserve(kNodes);
    for (int i = 0; i < kNodes; ++i) keys.emplace_back(&arena[i], static_cast<unsigned>(i & 7));

    std::vector<size_t> seq;
    seq.reserve(kNodes * 2);
    for (int i = 0; i < kNodes; ++i) {
        seq.push_back(static_cast<size_t>(i));
        if ((i % 2) == 0 && i > 0) seq.push_back(static_cast<size_t>(rng() % static_cast<size_t>(i)));
    }

    uint64_t sink = 0;
    auto pair_key = [&](size_t i) -> auto const & { return keys[i]; };
    auto ptr_key  = [&](size_t i) { return &arena[i]; };

    double ms_rec_std  = bench_map<std::unordered_map<std::pair<MockObj *, unsigned>, uint64_t, PairPtrU32Hash>>(kRounds, seq, pair_key, sink);
    double ms_rec_flat = bench_map<lean::flat_hash_map<std::pair<MockObj *, unsigned>, uint64_t, PairPtrU32Hash>>(kRounds, seq, pair_key, sink);
    double ms_ptr_std  = bench_map<std::unordered_map<MockObj *, uint64_t>>(kRounds, seq, ptr_key, sink);
    double ms_ptr_flat = bench_map<lean::flat_hash_map<MockObj *, uint64_t>>(kRounds, seq, ptr_key, sink);

    std::printf(
        "BENCH (SSE2=%d, NEON=%d, sink=%llu):\n"
        "  replace_rec_fn (pair<ptr,u32>): std=%.2f ms, flat=%.2f ms (%.2fx faster)\n"
        "  replace_fn     (ptr):           std=%.2f ms, flat=%.2f ms (%.2fx faster)\n",
        LEAN_FLAT_HASH_SSE2, LEAN_FLAT_HASH_NEON, static_cast<unsigned long long>(sink),
        ms_rec_std, ms_rec_flat, ms_rec_std / ms_rec_flat,
        ms_ptr_std, ms_ptr_flat, ms_ptr_std / ms_ptr_flat);
}

} // namespace

int main(int argc, char ** argv) {
    test_empty_and_basic();
    test_self_aliasing_growth();
    test_capacity_overflow_and_exact_reserve();
    test_throwing_hasher_rollback();
    test_overloaded_addressof_key();
    test_lean_sites_and_raii();
    test_exception_safety();
    test_adversarial_hashes_and_tombstones();
    test_differential_fuzz();
    std::printf("ALL FLAT_HASH UNIT + SELF-ALIAS + OVERFLOW + ROLLBACK + RAII + 200K FUZZ TESTS PASSED (SSE2=%d, NEON=%d)\n",
                LEAN_FLAT_HASH_SSE2, LEAN_FLAT_HASH_NEON);
    if (argc > 1 && std::strcmp(argv[1], "--bench") == 0) run_benchmark();
    return 0;
}
