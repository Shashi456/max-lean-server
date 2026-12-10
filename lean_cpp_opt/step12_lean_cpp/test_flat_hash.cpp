#include "flat_hash.h"

#include <algorithm>
#include <cassert>
#include <chrono>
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

struct FakeObj {
    uint32_t tag;
    uint32_t hash_val;
    uint64_t payload;
};

struct RefObj {
    static int64_t live;
    static int64_t ctors;
    static int64_t dtors;
    static int64_t copies;
    static int64_t moves;

    uint64_t id;
    uint32_t h;
    bool moved_from;

    RefObj() noexcept : id(0), h(0), moved_from(false) {
        ++live;
        ++ctors;
    }

    explicit RefObj(uint64_t id_, uint32_t h_ = 0) noexcept
        : id(id_), h(h_ ? h_ : static_cast<uint32_t>(id_ * 2654435761u)), moved_from(false) {
        ++live;
        ++ctors;
    }

    RefObj(RefObj const & o) noexcept : id(o.id), h(o.h), moved_from(false) {
        ++live;
        ++copies;
    }

    RefObj(RefObj && o) noexcept : id(o.id), h(o.h), moved_from(false) {
        o.moved_from = true;
        ++live;
        ++moves;
    }

    RefObj & operator=(RefObj const & o) noexcept {
        id = o.id;
        h = o.h;
        moved_from = false;
        ++copies;
        return *this;
    }

    RefObj & operator=(RefObj && o) noexcept {
        id = o.id;
        h = o.h;
        moved_from = false;
        o.moved_from = true;
        ++moves;
        return *this;
    }

    ~RefObj() noexcept {
        --live;
        ++dtors;
    }

    bool operator==(RefObj const & o) const noexcept {
        return id == o.id;
    }

    static void reset_counters() noexcept {
        live = ctors = dtors = copies = moves = 0;
    }
};

int64_t RefObj::live = 0;
int64_t RefObj::ctors = 0;
int64_t RefObj::dtors = 0;
int64_t RefObj::copies = 0;
int64_t RefObj::moves = 0;

struct RefObjHash {
    unsigned operator()(RefObj const & o) const noexcept {
        return o.h;
    }
};

struct ThrowingVal {
    static int64_t live;
    static int64_t fail_countdown;

    uint64_t val;

    explicit ThrowingVal(uint64_t v = 0) : val(v) {
        if (fail_countdown > 0 && --fail_countdown == 0) {
            throw std::runtime_error("injected ctor failure");
        }
        ++live;
    }

    ThrowingVal(ThrowingVal const & o) : val(o.val) {
        if (fail_countdown > 0 && --fail_countdown == 0) {
            throw std::runtime_error("injected copy failure");
        }
        ++live;
    }

    ThrowingVal(ThrowingVal && o) : val(o.val) {
        if (fail_countdown > 0 && --fail_countdown == 0) {
            throw std::runtime_error("injected move failure");
        }
        ++live;
    }

    ThrowingVal & operator=(ThrowingVal const & o) {
        if (fail_countdown > 0 && --fail_countdown == 0) {
            throw std::runtime_error("injected assign failure");
        }
        val = o.val;
        return *this;
    }

    ~ThrowingVal() noexcept {
        --live;
    }
};

int64_t ThrowingVal::live = 0;
int64_t ThrowingVal::fail_countdown = 0;

// Hasher that is nothrow-movable (policy contract) but can throw from operator().
struct ThrowingIntHash {
    static int64_t fail_countdown;
    size_t operator()(int k) const {
        if (fail_countdown > 0 && --fail_countdown == 0) {
            throw std::runtime_error("injected hash failure");
        }
        return static_cast<size_t>(k) * 2654435761u;
    }
};
int64_t ThrowingIntHash::fail_countdown = 0;

struct ThrowingRefHash {
    static int64_t fail_countdown;
    size_t operator()(RefObj const & o) const {
        if (fail_countdown > 0 && --fail_countdown == 0) {
            throw std::runtime_error("injected ref hash failure");
        }
        return o.h;
    }
};
int64_t ThrowingRefHash::fail_countdown = 0;

struct ConstantZeroHash {
    unsigned operator()(uint64_t) const noexcept { return 0u; }
};

struct Low32Hash {
    unsigned operator()(uint64_t k) const noexcept { return static_cast<unsigned>(k); }
};

struct ReplaceRecHasher {
    unsigned operator()(std::pair<FakeObj *, unsigned> const & k) const noexcept {
        return static_cast<unsigned>(reinterpret_cast<uintptr_t>(k.first) >> 4) ^ (k.second * 31u);
    }
};

struct ExprEqHasher {
    unsigned operator()(std::pair<FakeObj *, FakeObj *> const & k) const noexcept {
        unsigned a = static_cast<unsigned>(reinterpret_cast<uintptr_t>(k.first) >> 4);
        unsigned b = static_cast<unsigned>(reinterpret_cast<uintptr_t>(k.second) >> 4);
        return a * 31u + b;
    }
};

struct ShareCommonSetHash {
    size_t operator()(FakeObj * o) const noexcept {
        return o->hash_val;
    }
};

struct ShareCommonSetEq {
    bool operator()(FakeObj * a, FakeObj * b) const noexcept {
        return a->tag == b->tag && a->payload == b->payload;
    }
};

template <typename T>
struct DummyAllocator {};

void require(bool cond, char const * msg, int line) {
    if (!cond) {
        std::fprintf(stderr, "FAIL line %d: %s\n", line, msg);
        std::abort();
    }
}

#define CHECK(cond) require((cond), #cond, __LINE__)

void test_empty_and_basic() {
    lean::flat_hash_map<int, int> m;
    CHECK(m.empty());
    CHECK(m.size() == 0);
    CHECK(m.capacity() == 0);
    CHECK(m.begin() == m.end());
    CHECK(m.cbegin() == m.cend());
    CHECK(m.find(42) == m.end());
    CHECK(m.count(42) == 0);
    CHECK(!m.contains(42));
    CHECK(m.erase(42) == 0);
    m.clear();
    CHECK(m.capacity() == 0);

    lean::flat_hash_map<int, int> m2(m);
    CHECK(m2.capacity() == 0 && m2.empty());
    lean::flat_hash_map<int, int> m3(std::move(m2));
    CHECK(m3.capacity() == 0 && m3.empty());

    lean::flat_hash_map<int, int> init_m = {{1, 10}, {2, 20}, {3, 30}};
    CHECK(init_m.size() == 3);
    CHECK(init_m.at(2) == 20);
    bool threw = false;
    try {
        (void)init_m.at(999);
    } catch (std::out_of_range const &) {
        threw = true;
    }
    CHECK(threw);
    init_m[4] = 40;
    CHECK(init_m[4] == 40);
    auto r1 = init_m.insert_or_assign(4, 44);
    CHECK(!r1.second && r1.first->second == 44);
    auto r2 = init_m.insert_or_assign(5, 55);
    CHECK(r2.second && r2.first->second == 55);

    lean::flat_hash_set<int> s;
    CHECK(s.empty() && s.capacity() == 0 && s.begin() == s.end());
    CHECK(s.find(1) == s.end() && s.erase(1) == 0);
    auto sr = s.insert(7);
    CHECK(sr.second && *sr.first == 7);
    CHECK(!s.insert(7).second);
    CHECK(s.contains(7) && s.count(7) == 1);
    CHECK(s.erase(7) == 1 && s.empty());
}

void test_self_aliasing_growth() {
    // Regression for P0-1: growth must construct new slot BEFORE freeing old buffer,
    // so references into `*this` passed as insertion arguments never dangle.
    lean::flat_hash_map<int, std::string> m;
    for (int i = 0; i < 13; ++i) {
        m.emplace(i, "payload-long-string-exceeding-sso-" + std::to_string(i));
    }
    CHECK(m.capacity() == 15 && m.size() == 13);

    // Next insert triggers growth 15 -> 31 while reading m.at(0) from old buffer.
    auto r1 = m.emplace(100, m.at(0));
    CHECK(r1.second);
    CHECK(m.capacity() == 31);
    CHECK(r1.first->second == "payload-long-string-exceeding-sso-0");

    // Fill to cap 31 max_load (28), then trigger growth via try_emplace reading m.at(100).
    for (int i = 13; i < 27; ++i) {
        m.emplace(i, "payload-long-string-exceeding-sso-" + std::to_string(i));
    }
    CHECK(m.capacity() == 31 && m.size() == 28);
    auto r2 = m.try_emplace(101, m.at(100));
    CHECK(r2.second);
    CHECK(m.capacity() == 63);
    CHECK(r2.first->second == "payload-long-string-exceeding-sso-0");

    // Also test key-from-same-map via operator[] on growth boundary.
    lean::flat_hash_map<std::string, std::string> ms;
    for (int i = 0; i < 13; ++i) {
        std::string k = "key-long-string-exceeding-sso-" + std::to_string(i);
        std::string v = "next-key-long-string-exceeding-sso-" + std::to_string(i);
        ms.emplace(k, v);
    }
    CHECK(ms.capacity() == 15);
    std::string const & missing_key_ref = ms.at("key-long-string-exceeding-sso-0");
    ms[missing_key_ref] = "inserted-via-self-ref-key";
    CHECK(ms.capacity() == 31);
    CHECK(ms.at("next-key-long-string-exceeding-sso-0") == "inserted-via-self-ref-key");

    // Same-capacity tombstone-cleanup rebuild with self-aliasing value argument.
    lean::flat_hash_map<int, std::string, ConstantZeroHash> mt;
    for (int i = 0; i < 13; ++i) {
        mt.emplace(i, "tombstone-long-string-value-" + std::to_string(i));
    }
    // Erase 10 keys in a full collision chain -> leaves tombstones (since empty_before/after fail).
    for (int i = 0; i < 10; ++i) {
        CHECK(mt.erase(i) == 1);
    }
    // Insert new keys while reading surviving mt.at(12) across rebuild.
    for (int k = 1000; k < 1020; ++k) {
        auto r = mt.emplace(k, mt.at(12));
        CHECK(r.second && r.first->second == "tombstone-long-string-value-12");
    }
}

void test_capacity_overflow_and_exact_reserve() {
    // Regression for P0-2: checked arithmetic throws std::length_error instead of wrapping.
    lean::flat_hash_map<uint64_t, uint64_t> m;
    for (size_t bad : {std::numeric_limits<size_t>::max(),
                       std::numeric_limits<size_t>::max() / 2,
                       std::numeric_limits<size_t>::max() / 8}) {
        bool threw = false;
        try {
            m.reserve(bad);
        } catch (std::length_error const &) {
            threw = true;
        }
        CHECK(threw);
        CHECK(m.empty() && m.capacity() == 0);

        threw = false;
        try {
            lean::flat_hash_map<uint64_t, uint64_t> m_ctor(bad);
            (void)m_ctor;
        } catch (std::length_error const &) {
            threw = true;
        }
        CHECK(threw);
    }

    // Regression for P2-2: reserve(28) must select cap == 31 (max_load(31) == 28), not 63.
    lean::flat_hash_map<int, int> mr;
    mr.reserve(28);
    CHECK(mr.capacity() == 31);
    for (int i = 0; i < 28; ++i) {
        mr.emplace(i, i * 2);
    }
    CHECK(mr.capacity() == 31 && mr.size() == 28);

    // Regression for P2-1: terminating-group tombstone reuse even when EMPTY precedes
    // kDeleted in the same 16-byte group at cap == 31 with growth_left == 0.
    // Fill 28 keys colliding on 0 (occupies slots 0..27; slots 28..30 are EMPTY, 31 is SENTINEL).
    // Erase slot 1 (surrounded by 16+ full slots -> becomes a true kDeleted tombstone!).
    // Insert a key whose h1 & 31 == 28 (group starts with EMPTY 28..30, then SENTINEL 31, then
    // slot 0 FULL, then slot 1 kDeleted). Must pick slot 1 (kDeleted) and keep capacity == 31!
    {
        struct TargetedCap31Hash {
            size_t operator()(uint64_t k) const noexcept { return k; }
        };
        // Find a key whose finalize_hash(key) & 31 == 28, and 28 keys whose finalize_hash(k) & 31 == 0.
        std::vector<uint64_t> zero_keys;
        uint64_t probe28_key = 0;
        bool found28 = false;
        for (uint64_t x = 1; zero_keys.size() < 28 || !found28; ++x) {
            uint64_t h = lean::flat_hash_detail::finalize_hash(x);
            if ((h & 31u) == 0u && zero_keys.size() < 28) {
                zero_keys.push_back(x);
            } else if ((h & 31u) == 28u && !found28) {
                probe28_key = x;
                found28 = true;
            }
        }
        lean::flat_hash_map<uint64_t, uint64_t, TargetedCap31Hash> mt;
        mt.reserve(28);
        CHECK(mt.capacity() == 31);
        for (uint64_t k : zero_keys) {
            mt.emplace(k, k * 3);
        }
        CHECK(mt.capacity() == 31 && mt.size() == 28);
        // Slots 0..27 are full -> erasing slot 1 (zero_keys[1]) leaves a true kDeleted tombstone!
        CHECK(mt.erase(zero_keys[1]) == 1);
        // Probe at pos=28 sees EMPTY at lanes 0..2 before kDeleted at lane 5; must reuse lane 5
        // without triggering a rebuild (capacity stays 31 and address of existing element unchanged!).
        uint64_t const * stable_ptr = &mt.at(zero_keys[0]);
        auto res = mt.emplace(probe28_key, 123456ULL);
        CHECK(res.second && res.first->second == 123456ULL);
        CHECK(mt.capacity() == 31 && mt.size() == 28);
        CHECK(&mt.at(zero_keys[0]) == stable_ptr); // Proves ZERO rehash occurred!
    }
}

void test_throwing_hasher_rollback() {
    // Regression for P1-6: if Hash::operator() throws mid-rehash, neither map values
    // nor set keys in `*this` may be left moved-from or corrupted.
    RefObj::reset_counters();
    ThrowingIntHash::fail_countdown = 0;
    ThrowingRefHash::fail_countdown = 0;

    {
        lean::flat_hash_map<int, RefObj, ThrowingIntHash> fm;
        for (int i = 0; i < 13; ++i) {
            fm.emplace(i, RefObj(static_cast<uint64_t>(i + 100)));
        }
        CHECK(fm.capacity() == 15 && fm.size() == 13);
        int64_t live_before = RefObj::live;

        // Fail on 6th hash inside rehash(64) after 5 slots already migrated.
        ThrowingIntHash::fail_countdown = 6;
        bool threw = false;
        try {
            fm.rehash(64);
        } catch (std::runtime_error const &) {
            threw = true;
        }
        CHECK(threw);
        ThrowingIntHash::fail_countdown = 0;
        CHECK(fm.capacity() == 15 && fm.size() == 13);
        CHECK(RefObj::live == live_before);
        for (int i = 0; i < 13; ++i) {
            auto it = fm.find(i);
            CHECK(it != fm.end());
            CHECK(!it->second.moved_from);
            CHECK(it->second.id == static_cast<uint64_t>(i + 100));
        }

        // Same test on flat_hash_set<RefObj, ThrowingRefHash>: keys must not be moved-from!
        lean::flat_hash_set<RefObj, ThrowingRefHash> fs;
        for (uint64_t i = 1; i <= 13; ++i) {
            fs.insert(RefObj(i));
        }
        int64_t set_live_before = RefObj::live;
        ThrowingRefHash::fail_countdown = 6;
        threw = false;
        try {
            fs.rehash(64);
        } catch (std::runtime_error const &) {
            threw = true;
        }
        CHECK(threw);
        ThrowingRefHash::fail_countdown = 0;
        CHECK(fs.capacity() == 15 && fs.size() == 13);
        CHECK(RefObj::live == set_live_before);
        for (auto const & k : fs) {
            CHECK(!k.moved_from);
        }
        for (uint64_t i = 1; i <= 13; ++i) {
            CHECK(fs.contains(RefObj(i)));
        }
    }
    CHECK(RefObj::live == 0);
}

void test_lean_sites_and_raii() {
    RefObj::reset_counters();
    std::vector<FakeObj> objs(512);
    for (uint32_t i = 0; i < 512; ++i) {
        objs[i] = FakeObj{i % 64, i % 64 * 7919u, i % 64};
    }

    {
        lean::flat_hash_map<std::pair<FakeObj *, unsigned>, RefObj, ReplaceRecHasher,
                            std::equal_to<std::pair<FakeObj *, unsigned>>,
                            DummyAllocator<std::pair<std::pair<FakeObj *, unsigned> const, RefObj>>>
            rec_cache;
        for (unsigned i = 0; i < 200; ++i) {
            auto key = std::make_pair(&objs[i], i % 7);
            auto res = rec_cache.emplace(key, RefObj(i + 1));
            CHECK(res.second);
            CHECK(res.first->second.id == i + 1);
        }
        auto dup = rec_cache.insert(std::make_pair(std::make_pair(&objs[5], 5u), RefObj(9999)));
        CHECK(!dup.second && dup.first->second.id == 6);

        lean::flat_hash_map<FakeObj *, RefObj, std::hash<FakeObj *>, std::equal_to<FakeObj *>,
                            DummyAllocator<std::pair<FakeObj * const, RefObj>>>
            ptr_cache;
        for (unsigned i = 0; i < 300; ++i) {
            auto r = ptr_cache.insert(std::make_pair(&objs[i], RefObj(1000 + i)));
            CHECK(r.second);
        }
        CHECK(ptr_cache.size() == 300);
        for (unsigned i = 0; i < 300; ++i) {
            auto it = ptr_cache.find(&objs[i]);
            CHECK(it != ptr_cache.end() && it->second.id == 1000 + i);
        }
        ptr_cache.clear();
        CHECK(ptr_cache.empty() && ptr_cache.capacity() > 0);
        CHECK(ptr_cache.emplace(&objs[0], RefObj(777)).second);
        CHECK(ptr_cache.find(&objs[0])->second.id == 777);

        // sharecommon_quick_fn borrowed-pointer pattern: pointers come from live DAG,
        // no owning RC held inside m_cache/m_set; clear/destroy never invokes structural eq/hash.
        lean::flat_hash_map<FakeObj *, FakeObj *> sc_map;
        lean::flat_hash_set<FakeObj *, ShareCommonSetHash, ShareCommonSetEq> sc_set(
            0, ShareCommonSetHash{}, ShareCommonSetEq{});
        for (unsigned i = 0; i < 512; ++i) {
            auto ins = sc_set.insert(&objs[i]);
            sc_map.emplace(&objs[i], *ins.first);
        }
        CHECK(sc_set.size() == 64);
        CHECK(sc_map.size() == 512);
        size_t visited = 0;
        for (FakeObj * p : sc_set) {
            CHECK(p != nullptr);
            ++visited;
        }
        CHECK(visited == 64);

        lean::flat_hash_set<std::pair<FakeObj *, FakeObj *>, ExprEqHasher> eqv;
        for (unsigned i = 0; i < 200; ++i) {
            CHECK(eqv.emplace(&objs[i], &objs[i + 1]).second);
            CHECK(!eqv.insert(std::make_pair(&objs[i], &objs[i + 1])).second);
        }
        CHECK(eqv.size() == 200);

        lean::flat_hash_map<RefObj, RefObj, RefObjHash> emap_e;
        lean::flat_hash_map<RefObj, unsigned, RefObjHash> emap_u;
        for (unsigned i = 1; i <= 150; ++i) {
            emap_e.emplace(RefObj(i), RefObj(i * 10));
            emap_u.emplace(RefObj(i), i * 3);
        }
        auto emap_copy = emap_e;
        lean::flat_hash_map<RefObj, RefObj, RefObjHash> emap_assign;
        emap_assign = emap_copy;
        auto * self_ptr = &emap_assign;
        emap_assign = *self_ptr;
        CHECK(emap_assign.size() == 150);
        for (unsigned i = 1; i <= 150; ++i) {
            auto it = emap_assign.find(RefObj(i));
            CHECK(it != emap_assign.end() && it->second.id == i * 10);
            auto itu = emap_u.find(RefObj(i));
            CHECK(itu != emap_u.end() && itu->second == i * 3);
        }

        lean::flat_hash_set<FakeObj *> seen;
        for (unsigned i = 0; i < 256; ++i) {
            CHECK(seen.insert(&objs[i]).second);
            CHECK(!seen.insert(&objs[i]).second);
        }
        CHECK(seen.size() == 256);

        lean::flat_hash_set<FakeObj *, lean::ptr_hash<FakeObj>> ph_set;
        lean::flat_hash_set<std::pair<FakeObj *, FakeObj *>, lean::ptr_pair_hash> pp_set;
        lean::flat_hash_set<std::pair<FakeObj *, unsigned>, lean::ptr_u32_hash> pu_set;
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
        for (int i = 0; i < 13; ++i) {
            m.try_emplace(i, static_cast<uint64_t>(i * 10));
        }
        CHECK(m.size() == 13);
        CHECK(ThrowingVal::live == 13);

        // Throw during growth-triggered insert (slot construction into fresh RawBuffer).
        ThrowingVal::fail_countdown = 1;
        bool threw = false;
        try {
            m.try_emplace(100, 1000u);
        } catch (std::runtime_error const &) {
            threw = true;
        }
        CHECK(threw);
        CHECK(m.size() == 13 && m.capacity() == 15);
        CHECK(!m.contains(100));
        CHECK(ThrowingVal::live == 13);

        // Throw midway through explicit rehash.
        ThrowingVal::fail_countdown = 5;
        threw = false;
        try {
            m.rehash(64);
        } catch (std::runtime_error const &) {
            threw = true;
        }
        CHECK(threw);
        CHECK(m.size() == 13 && m.capacity() == 15);
        CHECK(ThrowingVal::live == 13);
        for (int i = 0; i < 13; ++i) {
            auto it = m.find(i);
            CHECK(it != m.end() && it->second.val == static_cast<uint64_t>(i * 10));
        }
    }

    CHECK(ThrowingVal::live == 0);
}

void test_adversarial_hashes_and_tombstones() {
    {
        lean::flat_hash_map<uint64_t, uint64_t, ConstantZeroHash> m;
        std::unordered_map<uint64_t, uint64_t> ref;
        for (uint64_t i = 0; i < 200; ++i) {
            m.emplace(i, i * 17);
            ref.emplace(i, i * 17);
        }
        CHECK(m.size() == 200);
        for (uint64_t i = 0; i < 200; i += 2) {
            CHECK(m.erase(i) == 1);
            ref.erase(i);
        }
        for (uint64_t i = 0; i < 200; ++i) {
            auto it = m.find(i);
            if (i % 2 == 0) {
                CHECK(it == m.end());
            } else {
                CHECK(it != m.end() && it->second == i * 17);
            }
        }
        for (uint64_t i = 200; i < 350; ++i) {
            m.emplace(i, i * 17);
            ref.emplace(i, i * 17);
        }
        CHECK(m.size() == ref.size());
        for (auto const & kv : ref) {
            auto it = m.find(kv.first);
            CHECK(it != m.end() && it->second == kv.second);
        }
    }

    {
        lean::flat_hash_map<uint64_t, uint64_t, Low32Hash> m;
        for (uint64_t i = 0; i < 5000; ++i) {
            m.emplace(i, i ^ 0x55555555ULL);
        }
        CHECK(m.size() == 5000);
        for (uint64_t i = 0; i < 5000; ++i) {
            auto it = m.find(i);
            CHECK(it != m.end() && it->second == (i ^ 0x55555555ULL));
        }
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
            if (round >= 2) {
                max_cap_seen = std::max(max_cap_seen, m.capacity());
            }
            for (size_t i = 0; i < 295; ++i) {
                CHECK(m.erase(batch[i]) == 1);
                ref.erase(batch[i]);
            }
        }
        CHECK(max_cap_seen <= 2047);
        CHECK(m.size() == ref.size());
        for (auto const & kv : ref) {
            auto it = m.find(kv.first);
            CHECK(it != m.end() && it->second == kv.second);
        }
    }

    {
        lean::flat_hash_map<int, int> m;
        for (int i = 0; i < 100; ++i) {
            m.emplace(i, i * 2);
        }
        size_t erased = 0;
        for (auto it = m.begin(); it != m.end();) {
            if ((it->first & 1) == 0) {
                it = m.erase(it);
                ++erased;
            } else {
                ++it;
            }
        }
        CHECK(erased == 50 && m.size() == 50);
        for (int i = 0; i < 100; ++i) {
            CHECK(m.contains(i) == ((i & 1) == 1));
        }
        for (auto it = m.begin(); it != m.end();) {
            it = m.erase(it);
        }
        CHECK(m.empty() && m.begin() == m.end());
    }
}

void test_differential_fuzz() {
    RefObj::reset_counters();
    std::mt19937_64 rng(0xC0FFEE123456789ULL);

    {
        lean::flat_hash_map<uint64_t, RefObj> fm;
        std::unordered_map<uint64_t, uint64_t> om;
        lean::flat_hash_set<uint64_t> fs;
        std::unordered_set<uint64_t> os;

        constexpr int kOps = 200000;
        for (int op = 0; op < kOps; ++op) {
            uint64_t action = rng() % 100;
            uint64_t key = rng() % 2048;

            if (action < 35) {
                uint64_t val = rng();
                auto r1 = fm.emplace(key, RefObj(val));
                auto r2 = om.emplace(key, val);
                CHECK(r1.second == r2.second);
                CHECK(r1.first->second.id == r2.first->second);

                auto s1 = fs.insert(key);
                auto s2 = os.insert(key);
                CHECK(s1.second == s2.second);
            } else if (action < 45) {
                uint64_t val = rng();
                auto r1 = fm.insert_or_assign(key, RefObj(val));
                auto r2 = om.insert_or_assign(key, val);
                CHECK(r1.second == r2.second);
                CHECK(r1.first->second.id == r2.first->second);
            } else if (action < 70) {
                auto i1 = fm.find(key);
                auto i2 = om.find(key);
                CHECK((i1 == fm.end()) == (i2 == om.end()));
                if (i1 != fm.end()) {
                    CHECK(i1->second.id == i2->second);
                }
                CHECK(fs.contains(key) == (os.find(key) != os.end()));
            } else if (action < 92) {
                size_t e1 = fm.erase(key);
                size_t e2 = om.erase(key);
                CHECK(e1 == e2);

                size_t se1 = fs.erase(key);
                size_t se2 = os.erase(key);
                CHECK(se1 == se2);
            } else if (action < 95) {
                auto i1 = fm.find(key);
                if (i1 != fm.end()) {
                    auto next = fm.erase(i1);
                    (void)next;
                    CHECK(om.erase(key) == 1);
                }
            } else if (action < 97) {
                fm.reserve(rng() % 512);
            } else if (action == 97 && (op % 10) == 0) {
                auto copy = fm;
                fm = std::move(copy);
            } else if (action >= 98) {
                CHECK(fm.size() == om.size());
                CHECK(fs.size() == os.size());
                size_t seen = 0;
                for (auto const & kv : fm) {
                    auto it = om.find(kv.first);
                    CHECK(it != om.end() && it->second == kv.second.id);
                    ++seen;
                }
                CHECK(seen == om.size());
                size_t sseen = 0;
                for (uint64_t k : fs) {
                    CHECK(os.count(k) == 1);
                    ++sseen;
                }
                CHECK(sseen == os.size());
                fm.clear();
                om.clear();
                fs.clear();
                os.clear();
            }
            CHECK(fm.size() == om.size());
            CHECK(fs.size() == os.size());
        }
    }

    CHECK(RefObj::live == 0);
}

void run_benchmark() {
    constexpr int kRounds = 400;
    constexpr int kNodes = 4096;

    std::vector<FakeObj> arena(kNodes);
    std::mt19937_64 rng(42);
    std::vector<std::pair<FakeObj *, unsigned>> keys;
    keys.reserve(kNodes * 2);
    for (int i = 0; i < kNodes; ++i) {
        keys.emplace_back(&arena[i], static_cast<unsigned>(i & 7));
    }
    std::vector<size_t> seq;
    seq.reserve(kNodes * 2);
    for (int i = 0; i < kNodes; ++i) {
        seq.push_back(static_cast<size_t>(i));
        if ((i % 2) == 0 && i > 0) {
            seq.push_back(static_cast<size_t>(rng() % static_cast<size_t>(i)));
        }
    }

    uint64_t sink = 0;
    auto t0 = std::chrono::steady_clock::now();
    for (int r = 0; r < kRounds; ++r) {
        std::unordered_map<std::pair<FakeObj *, unsigned>, uint64_t, ReplaceRecHasher> m;
        for (size_t idx : seq) {
            auto const & k = keys[idx];
            auto it = m.find(k);
            if (it == m.end()) {
                m.emplace(k, idx + 1);
            } else {
                sink += it->second;
            }
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    for (int r = 0; r < kRounds; ++r) {
        lean::flat_hash_map<std::pair<FakeObj *, unsigned>, uint64_t, ReplaceRecHasher> m;
        for (size_t idx : seq) {
            auto const & k = keys[idx];
            auto it = m.find(k);
            if (it == m.end()) {
                m.emplace(k, idx + 1);
            } else {
                sink += it->second;
            }
        }
    }
    auto t2 = std::chrono::steady_clock::now();

    auto t3 = std::chrono::steady_clock::now();
    for (int r = 0; r < kRounds; ++r) {
        std::unordered_map<FakeObj *, uint64_t> m;
        for (size_t idx : seq) {
            FakeObj * k = &arena[idx];
            auto it = m.find(k);
            if (it == m.end()) {
                m.emplace(k, idx + 1);
            } else {
                sink += it->second;
            }
        }
    }
    auto t4 = std::chrono::steady_clock::now();
    for (int r = 0; r < kRounds; ++r) {
        lean::flat_hash_map<FakeObj *, uint64_t> m;
        for (size_t idx : seq) {
            FakeObj * k = &arena[idx];
            auto it = m.find(k);
            if (it == m.end()) {
                m.emplace(k, idx + 1);
            } else {
                sink += it->second;
            }
        }
    }
    auto t5 = std::chrono::steady_clock::now();

    double ms_rec_std = std::chrono::duration<double, std::milli>(t1 - t0).count();
    double ms_rec_flat = std::chrono::duration<double, std::milli>(t2 - t1).count();
    double ms_ptr_std = std::chrono::duration<double, std::milli>(t4 - t3).count();
    double ms_ptr_flat = std::chrono::duration<double, std::milli>(t5 - t4).count();

    std::printf(
        "BENCH (SSE2=%d, NEON=%d, sink=%llu):\n"
        "  replace_rec_fn (pair<ptr,u32>): std=%.2f ms, flat=%.2f ms (%.2fx faster)\n"
        "  replace_fn     (ptr):           std=%.2f ms, flat=%.2f ms (%.2fx faster)\n",
        LEAN_FLAT_HASH_SSE2,
        LEAN_FLAT_HASH_NEON,
        static_cast<unsigned long long>(sink),
        ms_rec_std, ms_rec_flat, ms_rec_std / ms_rec_flat,
        ms_ptr_std, ms_ptr_flat, ms_ptr_std / ms_ptr_flat);
}

} // namespace

int main(int argc, char ** argv) {
    test_empty_and_basic();
    test_self_aliasing_growth();
    test_capacity_overflow_and_exact_reserve();
    test_throwing_hasher_rollback();
    test_lean_sites_and_raii();
    test_exception_safety();
    test_adversarial_hashes_and_tombstones();
    test_differential_fuzz();

    std::printf("ALL UNIT + SELF-ALIAS + OVERFLOW + ROLLBACK + RAII + 200K FUZZ TESTS PASSED (SSE2=%d, NEON=%d)\n",
                LEAN_FLAT_HASH_SSE2, LEAN_FLAT_HASH_NEON);

    if (argc > 1 && std::strcmp(argv[1], "--bench") == 0) {
        run_benchmark();
    }
    return 0;
}
