/*
Copyright (c) 2026 Lean Server Optimization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Self-contained SwissTable-inspired open-addressing flat hash map and set
for Lean 4's hot C++ kernel and runtime memoization caches.
*/
#pragma once

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <functional>
#include <initializer_list>
#include <iterator>
#include <limits>
#include <new>
#include <stdexcept>
#include <tuple>
#include <type_traits>
#include <utility>

#if defined(__has_include)
#  if __has_include(<lean/config.h>)
#    include <lean/config.h>
#  endif
#endif

#if defined(LEAN_MIMALLOC) && !defined(LEAN_FLAT_HASH_USE_STD_NEW)
#  if defined(__has_include)
#    if __has_include(<lean/mimalloc.h>)
#      include <lean/mimalloc.h>
#    else
#      include <mimalloc.h>
#    endif
#  else
#    include <lean/mimalloc.h>
#  endif
#endif

#if defined(__SSE2__) && !defined(LEAN_FLAT_HASH_FORCE_SCALAR)
#  include <emmintrin.h>
#  define LEAN_FLAT_HASH_SSE2 1
#  define LEAN_FLAT_HASH_NEON 0
#elif (defined(__ARM_NEON) || defined(__aarch64__)) && !defined(LEAN_FLAT_HASH_FORCE_SCALAR)
#  include <arm_neon.h>
#  define LEAN_FLAT_HASH_SSE2 0
#  define LEAN_FLAT_HASH_NEON 1
#else
#  define LEAN_FLAT_HASH_SSE2 0
#  define LEAN_FLAT_HASH_NEON 0
#endif

#if defined(__GNUC__) || defined(__clang__)
#  define LEAN_FH_LIKELY(x)   __builtin_expect(!!(x), 1)
#  define LEAN_FH_UNLIKELY(x) __builtin_expect(!!(x), 0)
#  define LEAN_FH_INLINE      __attribute__((always_inline)) inline
#  define LEAN_FH_NOINLINE    __attribute__((noinline))
#else
#  define LEAN_FH_LIKELY(x)   (x)
#  define LEAN_FH_UNLIKELY(x) (x)
#  define LEAN_FH_INLINE      inline
#  define LEAN_FH_NOINLINE
#endif

namespace lean {

namespace flat_hash_detail {

// Control byte layout:
//   FULL:      0x00..0x7F  (7-bit H2 tag; signed int8_t >= 0)
//   kSentinel: 0xFF (-1)   marks ctrl[cap] end-of-table boundary
//   kDeleted:  0xFE (-2)   tombstone
//   kEmpty:    0x80 (-128) never-occupied or reclaimed slot
constexpr int8_t kEmpty    = static_cast<int8_t>(0x80);
constexpr int8_t kDeleted  = static_cast<int8_t>(0xFE);
constexpr int8_t kSentinel = static_cast<int8_t>(0xFF);
constexpr size_t kGroupWidth = 16;

LEAN_FH_INLINE bool is_full(int8_t c) noexcept {
    return c >= 0;
}

LEAN_FH_INLINE bool is_empty(int8_t c) noexcept {
    return c == kEmpty;
}

LEAN_FH_INLINE bool is_empty_or_deleted(int8_t c) noexcept {
    return c < kSentinel;
}

LEAN_FH_INLINE unsigned ctz16(uint16_t mask) noexcept {
#if defined(__GNUC__) || defined(__clang__)
    return static_cast<unsigned>(__builtin_ctz(static_cast<unsigned>(mask)));
#else
    unsigned n = 0;
    while ((mask & 1u) == 0u) {
        mask >>= 1;
        ++n;
    }
    return n;
#endif
}

LEAN_FH_INLINE unsigned clz16(uint16_t mask) noexcept {
#if defined(__GNUC__) || defined(__clang__)
    return static_cast<unsigned>(__builtin_clz(static_cast<unsigned>(mask)) - (sizeof(unsigned) * 8u - 16u));
#else
    unsigned n = 0;
    while ((mask & 0x8000u) == 0u) {
        mask = static_cast<uint16_t>(mask << 1);
        ++n;
    }
    return n;
#endif
}

// Bijective 64-bit finalizer so 32-bit hashes (whose upper 32 bits are zero)
// and aligned pointers produce full entropy in both low H1 bits and top 7 H2 bits.
LEAN_FH_INLINE uint64_t finalize_hash(uint64_t h) noexcept {
    h ^= h >> 33;
    h *= 0xff51afd7ed558ccdULL;
    h ^= h >> 33;
    return h;
}

LEAN_FH_INLINE int8_t h2_tag(uint64_t h) noexcept {
    return static_cast<int8_t>(h >> 57); // 0..127 (high bit always 0)
}

LEAN_FH_INLINE size_t h1_index(uint64_t h) noexcept {
    return static_cast<size_t>(h);
}

template <typename Key>
struct default_hash : std::hash<Key> {};

template <typename T>
struct default_hash<T *> {
    LEAN_FH_INLINE uint64_t operator()(T * p) const noexcept {
        return static_cast<uint64_t>(reinterpret_cast<uintptr_t>(p));
    }
};

template <typename Key, typename Hash, typename KeyEqual>
constexpr bool kBypassPtrHash =
    std::is_pointer_v<Key> &&
    (std::is_same_v<Hash, std::hash<Key>> || std::is_same_v<Hash, default_hash<Key>>) &&
    std::is_same_v<KeyEqual, std::equal_to<Key>>;

template <typename Key, typename Hash, typename KeyEqual>
constexpr bool kNothrowComputeHash =
    kBypassPtrHash<Key, Hash, KeyEqual> ||
    noexcept(std::declval<Hash const &>()(std::declval<Key const &>()));

template <typename Key, typename Hash, typename KeyEqual>
LEAN_FH_INLINE uint64_t compute_hash(Hash const & hasher, Key const & k) noexcept(
    kNothrowComputeHash<Key, Hash, KeyEqual>) {
    if constexpr (kBypassPtrHash<Key, Hash, KeyEqual>) {
        // Bypass libc++'s out-of-line __murmur2_or_cityhash for pointer keys.
        return finalize_hash(static_cast<uint64_t>(reinterpret_cast<uintptr_t>(k)));
    } else {
        return finalize_hash(static_cast<uint64_t>(hasher(k)));
    }
}

struct Group {
#if LEAN_FLAT_HASH_SSE2
    __m128i ctrl;

    LEAN_FH_INLINE explicit Group(int8_t const * pos) noexcept {
        ctrl = _mm_loadu_si128(reinterpret_cast<__m128i const *>(pos));
    }

    LEAN_FH_INLINE uint16_t match_tag(int8_t tag) const noexcept {
        return static_cast<uint16_t>(_mm_movemask_epi8(_mm_cmpeq_epi8(ctrl, _mm_set1_epi8(tag))));
    }

    LEAN_FH_INLINE uint16_t match_empty() const noexcept {
        return static_cast<uint16_t>(_mm_movemask_epi8(_mm_cmpeq_epi8(ctrl, _mm_set1_epi8(kEmpty))));
    }

    LEAN_FH_INLINE uint16_t match_deleted() const noexcept {
        return static_cast<uint16_t>(_mm_movemask_epi8(_mm_cmpeq_epi8(ctrl, _mm_set1_epi8(kDeleted))));
    }

    LEAN_FH_INLINE uint16_t match_empty_or_deleted() const noexcept {
        // Signed comparison: kSentinel (-1) > c iff c is kEmpty (-128) or kDeleted (-2).
        return static_cast<uint16_t>(_mm_movemask_epi8(_mm_cmpgt_epi8(_mm_set1_epi8(kSentinel), ctrl)));
    }

    LEAN_FH_INLINE uint16_t match_full_or_sentinel() const noexcept {
        // Signed comparison: c > kDeleted (-2) iff c is kSentinel (-1) or FULL (0..127).
        return static_cast<uint16_t>(_mm_movemask_epi8(_mm_cmpgt_epi8(ctrl, _mm_set1_epi8(kDeleted))));
    }
#elif LEAN_FLAT_HASH_NEON
    int8x16_t ctrl;

    LEAN_FH_INLINE explicit Group(int8_t const * pos) noexcept {
        ctrl = vld1q_s8(pos);
    }

    LEAN_FH_INLINE static uint16_t movemask(uint8x16_t cmp) noexcept {
        static constexpr uint8_t kBits[16] = {
            1, 2, 4, 8, 16, 32, 64, 128,
            1, 2, 4, 8, 16, 32, 64, 128
        };
        uint8x16_t masked = vandq_u8(cmp, vld1q_u8(kBits));
        uint8x16_t p1 = vpaddq_u8(masked, masked);
        uint8x16_t p2 = vpaddq_u8(p1, p1);
        uint8x16_t p3 = vpaddq_u8(p2, p2);
        return vgetq_lane_u16(vreinterpretq_u16_u8(p3), 0);
    }

    LEAN_FH_INLINE uint16_t match_tag(int8_t tag) const noexcept {
        return movemask(vceqq_s8(ctrl, vdupq_n_s8(tag)));
    }

    LEAN_FH_INLINE uint16_t match_empty() const noexcept {
        return movemask(vceqq_s8(ctrl, vdupq_n_s8(kEmpty)));
    }

    LEAN_FH_INLINE uint16_t match_deleted() const noexcept {
        return movemask(vceqq_s8(ctrl, vdupq_n_s8(kDeleted)));
    }

    LEAN_FH_INLINE uint16_t match_empty_or_deleted() const noexcept {
        return movemask(vcltq_s8(ctrl, vdupq_n_s8(kSentinel)));
    }

    LEAN_FH_INLINE uint16_t match_full_or_sentinel() const noexcept {
        return movemask(vcgtq_s8(ctrl, vdupq_n_s8(kDeleted)));
    }
#else
    int8_t ctrl[kGroupWidth];

    LEAN_FH_INLINE explicit Group(int8_t const * pos) noexcept {
        std::memcpy(ctrl, pos, kGroupWidth);
    }

    LEAN_FH_INLINE uint16_t match_tag(int8_t tag) const noexcept {
        uint16_t mask = 0;
        for (unsigned i = 0; i < kGroupWidth; ++i) {
            mask = static_cast<uint16_t>(mask | (static_cast<uint16_t>(ctrl[i] == tag) << i));
        }
        return mask;
    }

    LEAN_FH_INLINE uint16_t match_empty() const noexcept {
        uint16_t mask = 0;
        for (unsigned i = 0; i < kGroupWidth; ++i) {
            mask = static_cast<uint16_t>(mask | (static_cast<uint16_t>(ctrl[i] == kEmpty) << i));
        }
        return mask;
    }

    LEAN_FH_INLINE uint16_t match_deleted() const noexcept {
        uint16_t mask = 0;
        for (unsigned i = 0; i < kGroupWidth; ++i) {
            mask = static_cast<uint16_t>(mask | (static_cast<uint16_t>(ctrl[i] == kDeleted) << i));
        }
        return mask;
    }

    LEAN_FH_INLINE uint16_t match_empty_or_deleted() const noexcept {
        uint16_t mask = 0;
        for (unsigned i = 0; i < kGroupWidth; ++i) {
            mask = static_cast<uint16_t>(mask | (static_cast<uint16_t>(ctrl[i] < kSentinel) << i));
        }
        return mask;
    }

    LEAN_FH_INLINE uint16_t match_full_or_sentinel() const noexcept {
        uint16_t mask = 0;
        for (unsigned i = 0; i < kGroupWidth; ++i) {
            mask = static_cast<uint16_t>(mask | (static_cast<uint16_t>(ctrl[i] > kDeleted) << i));
        }
        return mask;
    }
#endif
};

inline int8_t * empty_group() noexcept {
    alignas(16) static int8_t group[kGroupWidth] = {
        kSentinel, kEmpty, kEmpty, kEmpty, kEmpty, kEmpty, kEmpty, kEmpty,
        kEmpty,    kEmpty, kEmpty, kEmpty, kEmpty, kEmpty, kEmpty, kEmpty
    };
    return group;
}

inline void * alloc_aligned(size_t bytes, size_t alignment) {
#if defined(LEAN_MIMALLOC) && !defined(LEAN_FLAT_HASH_USE_STD_NEW)
    void * p = mi_malloc_aligned(bytes, alignment);
    if (LEAN_FH_UNLIKELY(!p)) {
        throw std::bad_alloc();
    }
    return p;
#else
    return ::operator new(bytes, std::align_val_t(alignment));
#endif
}

inline void free_aligned(void * p, size_t alignment) noexcept {
#if defined(LEAN_MIMALLOC) && !defined(LEAN_FLAT_HASH_USE_STD_NEW)
    (void)alignment;
    mi_free(p);
#else
    ::operator delete(p, std::align_val_t(alignment));
#endif
}

// Checked unsigned arithmetic helpers (portable fallback for non-Clang/GCC).
LEAN_FH_INLINE bool add_overflow(size_t a, size_t b, size_t * out) noexcept {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_add_overflow(a, b, out);
#else
    if (a > std::numeric_limits<size_t>::max() - b) return true;
    *out = a + b;
    return false;
#endif
}

LEAN_FH_INLINE bool mul_overflow(size_t a, size_t b, size_t * out) noexcept {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_mul_overflow(a, b, out);
#else
    if (a != 0 && b > std::numeric_limits<size_t>::max() / a) return true;
    *out = a * b;
    return false;
#endif
}

// Capacity is always 0 or 2^k - 1 (15, 31, 63, ...), where index `cap`
// holds kSentinel and indices `cap + 1 .. cap + 15` mirror `0 .. 14`.
// Fixed occupancy policy: max_load(cap) = cap - cap/8 (with cap==15 capped at 13),
// guaranteeing >= 2 EMPTY slots at cap==15 and >= 3 EMPTY slots for all cap>=31.
LEAN_FH_INLINE size_t max_load(size_t cap) noexcept {
    return cap - (cap >> 3) - (cap == 15 ? 1 : 0);
}

template <typename Slot>
constexpr size_t table_alignment() noexcept {
    return alignof(Slot) > kGroupWidth ? alignof(Slot) : kGroupWidth;
}

template <typename Slot>
inline void compute_layout(size_t cap, size_t * out_offset, size_t * out_total) {
    size_t const alignment = table_alignment<Slot>();
    size_t ctrl_bytes = 0;
    size_t padded = 0;
    size_t slot_bytes = 0;
    size_t total = 0;
    if (add_overflow(cap, kGroupWidth, &ctrl_bytes) ||
        add_overflow(ctrl_bytes, alignment - 1, &padded) ||
        mul_overflow(cap, sizeof(Slot), &slot_bytes)) {
        throw std::length_error("flat_hash capacity overflow");
    }
    size_t const offset = padded & ~(alignment - 1);
    if (add_overflow(offset, slot_bytes, &total)) {
        throw std::length_error("flat_hash capacity overflow");
    }
    *out_offset = offset;
    *out_total = total;
}

template <typename Slot>
inline size_t normalize_capacity(size_t min_elements) {
    if (min_elements == 0) return 0;
    size_t cap = 15;
    while (max_load(cap) < min_elements) {
        size_t next_cap = 0;
        if (mul_overflow(cap, size_t(2), &next_cap) || add_overflow(next_cap, size_t(1), &next_cap)) {
            throw std::length_error("flat_hash capacity overflow");
        }
        cap = next_cap;
    }
    // Validate that the chosen capacity's byte layout is representable.
    size_t offset = 0;
    size_t total = 0;
    compute_layout<Slot>(cap, &offset, &total);
    return cap;
}

template <typename Key, typename Slot, typename KeyExtractor, typename Hash, typename KeyEqual>
class flat_hash_table {
public:
    using key_type = Key;
    using value_type = Slot;
    using size_type = size_t;
    using difference_type = ptrdiff_t;
    using hasher = Hash;
    using key_equal = KeyEqual;

    template <bool IsConst>
    class iter_base {
        friend class flat_hash_table;
        friend class iter_base<!IsConst>;

        int8_t const * m_ctrl = nullptr;
        Slot * m_slot = nullptr;

        LEAN_FH_INLINE iter_base(int8_t const * ctrl, Slot * slot) noexcept
            : m_ctrl(ctrl), m_slot(slot) {}

        LEAN_FH_INLINE void skip_empty_or_deleted() noexcept {
            while (true) {
                Group g(m_ctrl);
                uint16_t mask = g.match_full_or_sentinel();
                if (LEAN_FH_LIKELY(mask != 0)) {
                    unsigned shift = ctz16(mask);
                    m_ctrl += shift;
                    m_slot += shift;
                    return;
                }
                m_ctrl += kGroupWidth;
                m_slot += kGroupWidth;
            }
        }

    public:
        using iterator_category = std::forward_iterator_tag;
        using value_type = Slot;
        using difference_type = ptrdiff_t;
        using pointer = std::conditional_t<IsConst, Slot const *, Slot *>;
        using reference = std::conditional_t<IsConst, Slot const &, Slot &>;

        iter_base() noexcept = default;

        template <bool OtherConst, std::enable_if_t<IsConst && !OtherConst, int> = 0>
        iter_base(iter_base<OtherConst> const & other) noexcept
            : m_ctrl(other.m_ctrl), m_slot(other.m_slot) {}

        LEAN_FH_INLINE reference operator*() const noexcept { return *m_slot; }
        LEAN_FH_INLINE pointer operator->() const noexcept { return m_slot; }

        LEAN_FH_INLINE iter_base & operator++() noexcept {
            ++m_ctrl;
            ++m_slot;
            skip_empty_or_deleted();
            return *this;
        }

        LEAN_FH_INLINE iter_base operator++(int) noexcept {
            iter_base tmp = *this;
            ++(*this);
            return tmp;
        }

        template <bool OtherConst>
        LEAN_FH_INLINE bool operator==(iter_base<OtherConst> const & other) const noexcept {
            return m_ctrl == other.m_ctrl;
        }

        template <bool OtherConst>
        LEAN_FH_INLINE bool operator!=(iter_base<OtherConst> const & other) const noexcept {
            return m_ctrl != other.m_ctrl;
        }
    };

    using iterator = iter_base<false>;
    using const_iterator = iter_base<true>;

private:
    int8_t * m_ctrl = empty_group();
    Slot * m_slots = nullptr;
    size_type m_cap = 0;
    size_type m_size = 0;
    size_type m_growth_left = 0;
    Hash m_hash;
    KeyEqual m_eq;

    static constexpr size_type kNpos = static_cast<size_type>(-1);
    static constexpr bool kNothrowHash = kNothrowComputeHash<Key, Hash, KeyEqual>;

    LEAN_FH_INLINE void set_ctrl(size_type idx, int8_t val) noexcept {
        m_ctrl[idx] = val;
        if (idx < kGroupWidth - 1) {
            m_ctrl[idx + m_cap + 1] = val;
        }
    }

    LEAN_FH_INLINE static void set_ctrl_in(int8_t * ctrl, size_type cap, size_type idx, int8_t val) noexcept {
        ctrl[idx] = val;
        if (idx < kGroupWidth - 1) {
            ctrl[idx + cap + 1] = val;
        }
    }

    LEAN_FH_INLINE static void init_empty_ctrl(int8_t * ctrl, size_type cap) noexcept {
        std::memset(ctrl, static_cast<unsigned char>(kEmpty), cap + kGroupWidth);
        ctrl[cap] = kSentinel;
    }

    struct RawBuffer {
        int8_t * ctrl = nullptr;
        Slot * slots = nullptr;
        size_type cap = 0;

        explicit RawBuffer(size_type cap_) : cap(cap_) {
            size_t offset = 0;
            size_t total = 0;
            compute_layout<Slot>(cap_, &offset, &total);
            void * raw = alloc_aligned(total, table_alignment<Slot>());
            ctrl = static_cast<int8_t *>(raw);
            slots = reinterpret_cast<Slot *>(static_cast<char *>(raw) + offset);
            init_empty_ctrl(ctrl, cap_);
        }

        RawBuffer(RawBuffer const &) = delete;
        RawBuffer & operator=(RawBuffer const &) = delete;

        ~RawBuffer() {
            if (ctrl) {
                if constexpr (!std::is_trivially_destructible_v<Slot>) {
                    for (size_type i = 0; i < cap; ++i) {
                        if (is_full(ctrl[i])) {
                            slots[i].~Slot();
                        }
                    }
                }
                free_aligned(ctrl, table_alignment<Slot>());
            }
        }

        void release() noexcept {
            ctrl = nullptr;
            slots = nullptr;
            cap = 0;
        }
    };

    void destroy_and_free() noexcept {
        if (m_cap != 0) {
            if (m_size != 0 && !std::is_trivially_destructible_v<Slot>) {
                for (size_type i = 0; i < m_cap; ++i) {
                    if (is_full(m_ctrl[i])) {
                        m_slots[i].~Slot();
                    }
                }
            }
            free_aligned(m_ctrl, table_alignment<Slot>());
        }
        m_ctrl = empty_group();
        m_slots = nullptr;
        m_cap = 0;
        m_size = 0;
        m_growth_left = 0;
    }

    LEAN_FH_INLINE static size_type find_first_empty_in(int8_t const * ctrl, size_type cap, uint64_t h) noexcept {
        size_type pos = h1_index(h) & cap;
        size_type step = 0;
        while (true) {
            Group g(ctrl + pos);
            uint16_t empty = g.match_empty();
            if (LEAN_FH_LIKELY(empty != 0)) {
                return (pos + ctz16(empty)) & cap;
            }
            step += kGroupWidth;
            pos = (pos + step) & cap;
        }
    }

    // Relocate all existing FULL entries into `next` while keeping `*this` intact on any exception.
    // Uses zero-copy move only when both hashing and relocation are guaranteed noexcept;
    // otherwise copies slots so rollback never leaves source entries moved-from.
    void migrate_existing_into(RawBuffer & next) {
        if (m_size == 0) return;
        for (size_type i = 0; i < m_cap; ++i) {
            if (is_full(m_ctrl[i])) {
                uint64_t h = compute_hash<Key, Hash, KeyEqual>(m_hash, KeyExtractor::key(m_slots[i]));
                size_type dst = find_first_empty_in(next.ctrl, next.cap, h);
                KeyExtractor::template relocate_construct<kNothrowHash>(&next.slots[dst], m_slots[i]);
                set_ctrl_in(next.ctrl, next.cap, dst, h2_tag(h));
            }
        }
    }

    void rehash_to(size_type new_cap) {
        RawBuffer next(new_cap);
        migrate_existing_into(next);
        size_type saved_size = m_size;
        destroy_and_free();
        m_ctrl = next.ctrl;
        m_slots = next.slots;
        m_cap = new_cap;
        m_size = saved_size;
        m_growth_left = max_load(new_cap) - saved_size;
        next.release();
    }

    size_type next_growth_capacity() const {
        if (m_cap == 0) {
            return 15;
        }
        if (m_size <= (max_load(m_cap) >> 1)) {
            // Tombstone-dominated table: rebuild into a fresh same-capacity buffer to purge tombstones.
            return m_cap;
        }
        size_type doubled = 0;
        if (mul_overflow(m_cap, size_type(2), &doubled) || add_overflow(doubled, size_type(1), &doubled)) {
            throw std::length_error("flat_hash capacity overflow");
        }
        return doubled;
    }

    LEAN_FH_INLINE size_type find_index(Key const & k) const {
        if (LEAN_FH_UNLIKELY(m_size == 0)) {
            return kNpos;
        }
        uint64_t h = compute_hash<Key, Hash, KeyEqual>(m_hash, k);
        int8_t tag = h2_tag(h);
        size_type pos = h1_index(h) & m_cap;
        size_type step = 0;
        while (true) {
            Group g(m_ctrl + pos);
            uint16_t matches = g.match_tag(tag);
            while (matches) {
                unsigned bit = ctz16(matches);
                matches = static_cast<uint16_t>(matches & (matches - 1));
                size_type idx = (pos + bit) & m_cap;
                if (LEAN_FH_LIKELY(m_eq(KeyExtractor::key(m_slots[idx]), k))) {
                    return idx;
                }
            }
            if (LEAN_FH_LIKELY(g.match_empty() != 0)) {
                return kNpos;
            }
            step += kGroupWidth;
            pos = (pos + step) & m_cap;
        }
    }

    void erase_at(size_type idx) noexcept {
        m_slots[idx].~Slot();
        --m_size;
        size_type index_before = (idx - kGroupWidth) & m_cap;
        uint16_t empty_before = Group(m_ctrl + index_before).match_empty();
        uint16_t empty_after = Group(m_ctrl + idx).match_empty();
        bool was_never_full = empty_before != 0 && empty_after != 0 &&
                              (ctz16(empty_after) + clz16(empty_before) < kGroupWidth);
        if (was_never_full) {
            set_ctrl(idx, kEmpty);
            ++m_growth_left;
        } else {
            set_ctrl(idx, kDeleted);
        }
    }

public:
    flat_hash_table() noexcept(std::is_nothrow_default_constructible_v<Hash> &&
                               std::is_nothrow_default_constructible_v<KeyEqual>)
        : m_hash(), m_eq() {}

    explicit flat_hash_table(size_type bucket_count,
                             Hash const & h = Hash(),
                             KeyEqual const & eq = KeyEqual())
        : m_hash(h), m_eq(eq) {
        if (bucket_count > 0) {
            rehash_to(normalize_capacity<Slot>(bucket_count));
        }
    }

    flat_hash_table(flat_hash_table const & other)
        : m_hash(other.m_hash), m_eq(other.m_eq) {
        if (other.m_size > 0) {
            size_type new_cap = normalize_capacity<Slot>(other.m_size);
            RawBuffer next(new_cap);
            for (size_type i = 0; i < other.m_cap; ++i) {
                if (is_full(other.m_ctrl[i])) {
                    uint64_t h = compute_hash<Key, Hash, KeyEqual>(m_hash, KeyExtractor::key(other.m_slots[i]));
                    size_type dst = find_first_empty_in(next.ctrl, new_cap, h);
                    ::new (static_cast<void *>(&next.slots[dst])) Slot(other.m_slots[i]);
                    set_ctrl_in(next.ctrl, new_cap, dst, h2_tag(h));
                }
            }
            m_ctrl = next.ctrl;
            m_slots = next.slots;
            m_cap = new_cap;
            m_size = other.m_size;
            m_growth_left = max_load(new_cap) - other.m_size;
            next.release();
        }
    }

    flat_hash_table(flat_hash_table && other) noexcept
        : m_ctrl(other.m_ctrl),
          m_slots(other.m_slots),
          m_cap(other.m_cap),
          m_size(other.m_size),
          m_growth_left(other.m_growth_left),
          m_hash(std::move(other.m_hash)),
          m_eq(std::move(other.m_eq)) {
        static_assert(std::is_nothrow_move_constructible_v<Hash> &&
                          std::is_nothrow_move_constructible_v<KeyEqual>,
                      "flat_hash requires nothrow-move-constructible Hash and KeyEqual");
        other.m_ctrl = empty_group();
        other.m_slots = nullptr;
        other.m_cap = 0;
        other.m_size = 0;
        other.m_growth_left = 0;
    }

    ~flat_hash_table() {
        destroy_and_free();
    }

    flat_hash_table & operator=(flat_hash_table const & other) {
        if (this != &other) {
            flat_hash_table tmp(other);
            swap(tmp);
        }
        return *this;
    }

    flat_hash_table & operator=(flat_hash_table && other) noexcept {
        static_assert(std::is_nothrow_move_assignable_v<Hash> &&
                          std::is_nothrow_move_assignable_v<KeyEqual>,
                      "flat_hash requires nothrow-move-assignable Hash and KeyEqual");
        if (this != &other) {
            destroy_and_free();
            m_ctrl = other.m_ctrl;
            m_slots = other.m_slots;
            m_cap = other.m_cap;
            m_size = other.m_size;
            m_growth_left = other.m_growth_left;
            m_hash = std::move(other.m_hash);
            m_eq = std::move(other.m_eq);
            other.m_ctrl = empty_group();
            other.m_slots = nullptr;
            other.m_cap = 0;
            other.m_size = 0;
            other.m_growth_left = 0;
        }
        return *this;
    }

    void swap(flat_hash_table & other) noexcept {
        static_assert(std::is_nothrow_swappable_v<Hash> &&
                          std::is_nothrow_swappable_v<KeyEqual>,
                      "flat_hash requires nothrow-swappable Hash and KeyEqual");
        using std::swap;
        swap(m_ctrl, other.m_ctrl);
        swap(m_slots, other.m_slots);
        swap(m_cap, other.m_cap);
        swap(m_size, other.m_size);
        swap(m_growth_left, other.m_growth_left);
        swap(m_hash, other.m_hash);
        swap(m_eq, other.m_eq);
    }

    LEAN_FH_INLINE size_type size() const noexcept { return m_size; }
    LEAN_FH_INLINE bool empty() const noexcept { return m_size == 0; }
    LEAN_FH_INLINE size_type capacity() const noexcept { return m_cap; }
    LEAN_FH_INLINE size_type bucket_count() const noexcept { return m_cap; }
    LEAN_FH_INLINE float load_factor() const noexcept {
        return m_cap == 0 ? 0.0f : static_cast<float>(m_size) / static_cast<float>(m_cap);
    }
    LEAN_FH_INLINE float max_load_factor() const noexcept {
        return m_cap == 0 ? 0.875f : static_cast<float>(max_load(m_cap)) / static_cast<float>(m_cap);
    }
    LEAN_FH_INLINE hasher hash_function() const { return m_hash; }
    LEAN_FH_INLINE key_equal key_eq() const { return m_eq; }

    LEAN_FH_INLINE iterator begin() noexcept {
        if (m_size == 0) return end();
        iterator it(m_ctrl, m_slots);
        it.skip_empty_or_deleted();
        return it;
    }

    LEAN_FH_INLINE const_iterator begin() const noexcept {
        if (m_size == 0) return end();
        const_iterator it(m_ctrl, m_slots);
        it.skip_empty_or_deleted();
        return it;
    }

    LEAN_FH_INLINE const_iterator cbegin() const noexcept { return begin(); }
    LEAN_FH_INLINE iterator end() noexcept { return iterator(m_ctrl + m_cap, m_slots + m_cap); }
    LEAN_FH_INLINE const_iterator end() const noexcept { return const_iterator(m_ctrl + m_cap, m_slots + m_cap); }
    LEAN_FH_INLINE const_iterator cend() const noexcept { return end(); }

    void clear() noexcept {
        if (m_cap == 0) return;
        if (m_size != 0 && !std::is_trivially_destructible_v<Slot>) {
            for (size_type i = 0; i < m_cap; ++i) {
                if (is_full(m_ctrl[i])) {
                    m_slots[i].~Slot();
                }
            }
        }
        init_empty_ctrl(m_ctrl, m_cap);
        m_size = 0;
        m_growth_left = max_load(m_cap);
    }

    void reserve(size_type n) {
        if (n <= m_size) return;
        size_type needed = normalize_capacity<Slot>(n);
        if (needed > m_cap) {
            rehash_to(needed);
        }
    }

    void rehash(size_type n) {
        size_type min_cap = normalize_capacity<Slot>(m_size);
        size_type target = n > 0 ? normalize_capacity<Slot>(n) : min_cap;
        if (target < min_cap) target = min_cap;
        if (target == 0) {
            destroy_and_free();
        } else {
            rehash_to(target);
        }
    }

    LEAN_FH_INLINE iterator find(Key const & k) {
        size_type idx = find_index(k);
        return idx == kNpos ? end() : iterator(m_ctrl + idx, m_slots + idx);
    }

    LEAN_FH_INLINE const_iterator find(Key const & k) const {
        size_type idx = find_index(k);
        return idx == kNpos ? end() : const_iterator(m_ctrl + idx, m_slots + idx);
    }

    LEAN_FH_INLINE size_type count(Key const & k) const {
        return find_index(k) == kNpos ? 0 : 1;
    }

    LEAN_FH_INLINE bool contains(Key const & k) const {
        return find_index(k) != kNpos;
    }

    size_type erase(Key const & k) {
        size_type idx = find_index(k);
        if (idx == kNpos) return 0;
        erase_at(idx);
        return 1;
    }

    iterator erase(const_iterator pos) noexcept {
        size_type idx = static_cast<size_type>(pos.m_ctrl - m_ctrl);
        erase_at(idx);
        iterator next(m_ctrl + idx + 1, m_slots + idx + 1);
        next.skip_empty_or_deleted();
        return next;
    }

    template <typename ConstructFn>
    LEAN_FH_NOINLINE std::pair<iterator, bool> emplace_grow(uint64_t h, int8_t tag, ConstructFn && construct_fn) {
        size_type new_cap = next_growth_capacity();
        RawBuffer next(new_cap);
        size_type new_idx = find_first_empty_in(next.ctrl, new_cap, h);
        // Construct new slot while old m_slots is still live (prevents self-aliasing UAF).
        construct_fn(&next.slots[new_idx]);
        set_ctrl_in(next.ctrl, new_cap, new_idx, tag);
        migrate_existing_into(next);
        size_type new_size = m_size + 1;
        destroy_and_free();
        m_ctrl = next.ctrl;
        m_slots = next.slots;
        m_cap = new_cap;
        m_size = new_size;
        m_growth_left = max_load(new_cap) - new_size;
        next.release();
        return {iterator(m_ctrl + new_idx, m_slots + new_idx), true};
    }

    // Probe for `k`; if absent, construct slot in-place via `construct_fn(Slot*)`.
    // Growth path constructs the new element in the fresh buffer BEFORE freeing old
    // storage so insertion arguments referencing elements of `*this` remain valid.
    template <typename ConstructFn>
    std::pair<iterator, bool> emplace_with_key(Key const & k, ConstructFn && construct_fn) {
        uint64_t h = compute_hash<Key, Hash, KeyEqual>(m_hash, k);
        int8_t tag = h2_tag(h);

        if (LEAN_FH_UNLIKELY(m_cap == 0)) {
            return emplace_grow(h, tag, std::forward<ConstructFn>(construct_fn));
        }

        bool const has_tombstones = (m_size + m_growth_left) < max_load(m_cap);
        size_type first_deleted = kNpos;
        size_type first_avail = kNpos;
        size_type pos = h1_index(h) & m_cap;
        size_type step = 0;
        while (true) {
            Group g(m_ctrl + pos);
            uint16_t matches = g.match_tag(tag);
            while (matches) {
                unsigned bit = ctz16(matches);
                matches = static_cast<uint16_t>(matches & (matches - 1));
                size_type idx = (pos + bit) & m_cap;
                if (LEAN_FH_LIKELY(m_eq(KeyExtractor::key(m_slots[idx]), k))) {
                    return {iterator(m_ctrl + idx, m_slots + idx), false};
                }
            }
            if (LEAN_FH_UNLIKELY(has_tombstones)) {
                if (first_deleted == kNpos) {
                    uint16_t del = g.match_deleted();
                    if (del != 0) {
                        first_deleted = (pos + ctz16(del)) & m_cap;
                    }
                }
                uint16_t empty = g.match_empty();
                if (LEAN_FH_LIKELY(empty != 0)) {
                    first_avail = (first_deleted != kNpos)
                                      ? first_deleted
                                      : ((pos + ctz16(empty)) & m_cap);
                    break;
                }
            } else {
                uint16_t empty = g.match_empty();
                if (LEAN_FH_LIKELY(empty != 0)) {
                    first_avail = (pos + ctz16(empty)) & m_cap;
                    break;
                }
            }
            step += kGroupWidth;
            pos = (pos + step) & m_cap;
        }

        bool const was_empty = is_empty(m_ctrl[first_avail]);
        if (LEAN_FH_UNLIKELY(was_empty && m_growth_left == 0)) {
            return emplace_grow(h, tag, std::forward<ConstructFn>(construct_fn));
        }

        construct_fn(&m_slots[first_avail]);
        set_ctrl(first_avail, tag);
        ++m_size;
        if (was_empty) {
            --m_growth_left;
        }
        return {iterator(m_ctrl + first_avail, m_slots + first_avail), true};
    }
};

template <typename Key, typename T>
struct map_extractor {
    using slot_type = std::pair<Key const, T>;

    LEAN_FH_INLINE static Key const & key(slot_type const & s) noexcept {
        return s.first;
    }

    template <bool NothrowHash>
    LEAN_FH_INLINE static void relocate_construct(slot_type * dst, slot_type & src) {
        if constexpr (NothrowHash &&
                      std::is_nothrow_copy_constructible_v<Key> &&
                      std::is_nothrow_move_constructible_v<T>) {
            ::new (static_cast<void *>(dst)) slot_type(src.first, std::move(src.second));
        } else {
            ::new (static_cast<void *>(dst)) slot_type(src);
        }
    }
};

template <typename Key>
struct set_extractor {
    using slot_type = Key;

    LEAN_FH_INLINE static Key const & key(slot_type const & s) noexcept {
        return s;
    }

    template <bool NothrowHash>
    LEAN_FH_INLINE static void relocate_construct(slot_type * dst, slot_type & src) {
        if constexpr (NothrowHash && std::is_nothrow_move_constructible_v<Key>) {
            ::new (static_cast<void *>(dst)) slot_type(std::move(src));
        } else {
            ::new (static_cast<void *>(dst)) slot_type(src);
        }
    }
};

} // namespace flat_hash_detail

template <typename T>
struct ptr_hash {
    LEAN_FH_INLINE size_t operator()(T * p) const noexcept {
        return static_cast<size_t>(flat_hash_detail::finalize_hash(
            static_cast<uint64_t>(reinterpret_cast<uintptr_t>(p))));
    }
};

struct ptr_pair_hash {
    template <typename A, typename B>
    LEAN_FH_INLINE size_t operator()(std::pair<A *, B *> const & p) const noexcept {
        uint64_t a = static_cast<uint64_t>(reinterpret_cast<uintptr_t>(p.first));
        uint64_t b = static_cast<uint64_t>(reinterpret_cast<uintptr_t>(p.second));
        return static_cast<size_t>(flat_hash_detail::finalize_hash(a ^ (b * 0x9e3779b97f4a7c15ULL)));
    }
};

struct ptr_u32_hash {
    template <typename A>
    LEAN_FH_INLINE size_t operator()(std::pair<A *, unsigned> const & p) const noexcept {
        uint64_t a = static_cast<uint64_t>(reinterpret_cast<uintptr_t>(p.first));
        uint64_t b = static_cast<uint64_t>(p.second);
        return static_cast<size_t>(flat_hash_detail::finalize_hash(a ^ (b * 0x9e3779b97f4a7c15ULL)));
    }
};

template <
    typename Key,
    typename T,
    typename Hash = flat_hash_detail::default_hash<Key>,
    typename KeyEqual = std::equal_to<Key>,
    typename /*IgnoredAlloc*/ = void>
class flat_hash_map {
    using table_type = flat_hash_detail::flat_hash_table<
        Key,
        std::pair<Key const, T>,
        flat_hash_detail::map_extractor<Key, T>,
        Hash,
        KeyEqual>;

    table_type m_table;

public:
    using key_type = Key;
    using mapped_type = T;
    using value_type = std::pair<Key const, T>;
    using size_type = size_t;
    using difference_type = ptrdiff_t;
    using hasher = Hash;
    using key_equal = KeyEqual;
    using reference = value_type &;
    using const_reference = value_type const &;
    using pointer = value_type *;
    using const_pointer = value_type const *;
    using iterator = typename table_type::iterator;
    using const_iterator = typename table_type::const_iterator;

    flat_hash_map() = default;

    explicit flat_hash_map(size_type bucket_count,
                           Hash const & h = Hash(),
                           KeyEqual const & eq = KeyEqual())
        : m_table(bucket_count, h, eq) {}

    flat_hash_map(std::initializer_list<value_type> init,
                  size_type bucket_count = 0,
                  Hash const & h = Hash(),
                  KeyEqual const & eq = KeyEqual())
        : m_table(bucket_count > init.size() ? bucket_count : init.size(), h, eq) {
        for (auto const & kv : init) {
            insert(kv);
        }
    }

    flat_hash_map(flat_hash_map const &) = default;
    flat_hash_map(flat_hash_map &&) noexcept = default;
    flat_hash_map & operator=(flat_hash_map const &) = default;
    flat_hash_map & operator=(flat_hash_map &&) noexcept = default;
    ~flat_hash_map() = default;

    void swap(flat_hash_map & other) noexcept {
        m_table.swap(other.m_table);
    }

    LEAN_FH_INLINE iterator begin() noexcept { return m_table.begin(); }
    LEAN_FH_INLINE const_iterator begin() const noexcept { return m_table.begin(); }
    LEAN_FH_INLINE const_iterator cbegin() const noexcept { return m_table.cbegin(); }
    LEAN_FH_INLINE iterator end() noexcept { return m_table.end(); }
    LEAN_FH_INLINE const_iterator end() const noexcept { return m_table.end(); }
    LEAN_FH_INLINE const_iterator cend() const noexcept { return m_table.cend(); }

    LEAN_FH_INLINE bool empty() const noexcept { return m_table.empty(); }
    LEAN_FH_INLINE size_type size() const noexcept { return m_table.size(); }
    LEAN_FH_INLINE size_type capacity() const noexcept { return m_table.capacity(); }
    LEAN_FH_INLINE size_type bucket_count() const noexcept { return m_table.bucket_count(); }
    LEAN_FH_INLINE float load_factor() const noexcept { return m_table.load_factor(); }
    LEAN_FH_INLINE float max_load_factor() const noexcept { return m_table.max_load_factor(); }
    LEAN_FH_INLINE hasher hash_function() const { return m_table.hash_function(); }
    LEAN_FH_INLINE key_equal key_eq() const { return m_table.key_eq(); }

    LEAN_FH_INLINE void clear() noexcept { m_table.clear(); }
    LEAN_FH_INLINE void reserve(size_type n) { m_table.reserve(n); }
    LEAN_FH_INLINE void rehash(size_type n) { m_table.rehash(n); }

    LEAN_FH_INLINE iterator find(Key const & k) { return m_table.find(k); }
    LEAN_FH_INLINE const_iterator find(Key const & k) const { return m_table.find(k); }
    LEAN_FH_INLINE size_type count(Key const & k) const { return m_table.count(k); }
    LEAN_FH_INLINE bool contains(Key const & k) const { return m_table.contains(k); }

    T & at(Key const & k) {
        auto it = m_table.find(k);
        if (LEAN_FH_UNLIKELY(it == m_table.end())) {
            throw std::out_of_range("flat_hash_map::at");
        }
        return it->second;
    }

    T const & at(Key const & k) const {
        auto it = m_table.find(k);
        if (LEAN_FH_UNLIKELY(it == m_table.end())) {
            throw std::out_of_range("flat_hash_map::at");
        }
        return it->second;
    }

    T & operator[](Key const & k) {
        return try_emplace(k).first->second;
    }

    T & operator[](Key && k) {
        return try_emplace(std::move(k)).first->second;
    }

    std::pair<iterator, bool> insert(value_type const & v) {
        return m_table.emplace_with_key(v.first, [&](value_type * slot) {
            ::new (static_cast<void *>(slot)) value_type(v);
        });
    }

    std::pair<iterator, bool> insert(value_type && v) {
        return m_table.emplace_with_key(v.first, [&](value_type * slot) {
            ::new (static_cast<void *>(slot)) value_type(std::move(v));
        });
    }

    template <typename P,
              std::enable_if_t<
                  !std::is_same_v<std::decay_t<P>, value_type> &&
                  std::is_constructible_v<value_type, P &&>,
                  int> = 0>
    std::pair<iterator, bool> insert(P && p) {
        return emplace(std::forward<P>(p));
    }

    template <typename InputIt>
    void insert(InputIt first, InputIt last) {
        for (; first != last; ++first) {
            insert(*first);
        }
    }

    void insert(std::initializer_list<value_type> init) {
        for (auto const & kv : init) {
            insert(kv);
        }
    }

    template <typename K, typename V,
              std::enable_if_t<std::is_same_v<std::decay_t<K>, Key>, int> = 0>
    std::pair<iterator, bool> emplace(K && k, V && v) {
        return m_table.emplace_with_key(k, [&](value_type * slot) {
            ::new (static_cast<void *>(slot)) value_type(
                std::piecewise_construct,
                std::forward_as_tuple(std::forward<K>(k)),
                std::forward_as_tuple(std::forward<V>(v)));
        });
    }

    template <typename K, typename V,
              std::enable_if_t<std::is_same_v<std::decay_t<K>, Key>, int> = 0>
    std::pair<iterator, bool> emplace(std::pair<K, V> const & p) {
        return m_table.emplace_with_key(p.first, [&](value_type * slot) {
            ::new (static_cast<void *>(slot)) value_type(p.first, p.second);
        });
    }

    template <typename K, typename V,
              std::enable_if_t<std::is_same_v<std::decay_t<K>, Key>, int> = 0>
    std::pair<iterator, bool> emplace(std::pair<K, V> & p) {
        return m_table.emplace_with_key(p.first, [&](value_type * slot) {
            ::new (static_cast<void *>(slot)) value_type(p.first, p.second);
        });
    }

    template <typename K, typename V,
              std::enable_if_t<std::is_same_v<std::decay_t<K>, Key>, int> = 0>
    std::pair<iterator, bool> emplace(std::pair<K, V> && p) {
        return m_table.emplace_with_key(p.first, [&](value_type * slot) {
            ::new (static_cast<void *>(slot)) value_type(std::move(p.first), std::move(p.second));
        });
    }

    template <typename... Args>
    std::pair<iterator, bool> emplace(Args &&... args) {
        value_type tmp(std::forward<Args>(args)...);
        return m_table.emplace_with_key(tmp.first, [&](value_type * slot) {
            ::new (static_cast<void *>(slot)) value_type(std::move(tmp));
        });
    }

    template <typename... Args>
    std::pair<iterator, bool> try_emplace(Key const & k, Args &&... args) {
        return m_table.emplace_with_key(k, [&](value_type * slot) {
            ::new (static_cast<void *>(slot)) value_type(
                std::piecewise_construct,
                std::forward_as_tuple(k),
                std::forward_as_tuple(std::forward<Args>(args)...));
        });
    }

    template <typename... Args>
    std::pair<iterator, bool> try_emplace(Key && k, Args &&... args) {
        return m_table.emplace_with_key(k, [&](value_type * slot) {
            ::new (static_cast<void *>(slot)) value_type(
                std::piecewise_construct,
                std::forward_as_tuple(std::move(k)),
                std::forward_as_tuple(std::forward<Args>(args)...));
        });
    }

    template <typename M>
    std::pair<iterator, bool> insert_or_assign(Key const & k, M && obj) {
        auto res = try_emplace(k, std::forward<M>(obj));
        if (!res.second) {
            res.first->second = std::forward<M>(obj);
        }
        return res;
    }

    template <typename M>
    std::pair<iterator, bool> insert_or_assign(Key && k, M && obj) {
        auto res = try_emplace(std::move(k), std::forward<M>(obj));
        if (!res.second) {
            res.first->second = std::forward<M>(obj);
        }
        return res;
    }

    LEAN_FH_INLINE size_type erase(Key const & k) { return m_table.erase(k); }
    LEAN_FH_INLINE iterator erase(const_iterator pos) noexcept { return m_table.erase(pos); }
    LEAN_FH_INLINE iterator erase(iterator pos) noexcept { return m_table.erase(const_iterator(pos)); }
};

template <
    typename Key,
    typename Hash = flat_hash_detail::default_hash<Key>,
    typename KeyEqual = std::equal_to<Key>,
    typename /*IgnoredAlloc*/ = void>
class flat_hash_set {
    using table_type = flat_hash_detail::flat_hash_table<
        Key,
        Key,
        flat_hash_detail::set_extractor<Key>,
        Hash,
        KeyEqual>;

    table_type m_table;

public:
    using key_type = Key;
    using value_type = Key;
    using size_type = size_t;
    using difference_type = ptrdiff_t;
    using hasher = Hash;
    using key_equal = KeyEqual;
    using reference = value_type const &;
    using const_reference = value_type const &;
    using pointer = value_type const *;
    using const_pointer = value_type const *;
    using iterator = typename table_type::const_iterator;
    using const_iterator = typename table_type::const_iterator;

    flat_hash_set() = default;

    explicit flat_hash_set(size_type bucket_count,
                           Hash const & h = Hash(),
                           KeyEqual const & eq = KeyEqual())
        : m_table(bucket_count, h, eq) {}

    flat_hash_set(std::initializer_list<value_type> init,
                  size_type bucket_count = 0,
                  Hash const & h = Hash(),
                  KeyEqual const & eq = KeyEqual())
        : m_table(bucket_count > init.size() ? bucket_count : init.size(), h, eq) {
        for (auto const & k : init) {
            insert(k);
        }
    }

    flat_hash_set(flat_hash_set const &) = default;
    flat_hash_set(flat_hash_set &&) noexcept = default;
    flat_hash_set & operator=(flat_hash_set const &) = default;
    flat_hash_set & operator=(flat_hash_set &&) noexcept = default;
    ~flat_hash_set() = default;

    void swap(flat_hash_set & other) noexcept {
        m_table.swap(other.m_table);
    }

    LEAN_FH_INLINE const_iterator begin() const noexcept { return m_table.begin(); }
    LEAN_FH_INLINE const_iterator cbegin() const noexcept { return m_table.cbegin(); }
    LEAN_FH_INLINE const_iterator end() const noexcept { return m_table.end(); }
    LEAN_FH_INLINE const_iterator cend() const noexcept { return m_table.cend(); }

    LEAN_FH_INLINE bool empty() const noexcept { return m_table.empty(); }
    LEAN_FH_INLINE size_type size() const noexcept { return m_table.size(); }
    LEAN_FH_INLINE size_type capacity() const noexcept { return m_table.capacity(); }
    LEAN_FH_INLINE size_type bucket_count() const noexcept { return m_table.bucket_count(); }
    LEAN_FH_INLINE float load_factor() const noexcept { return m_table.load_factor(); }
    LEAN_FH_INLINE float max_load_factor() const noexcept { return m_table.max_load_factor(); }
    LEAN_FH_INLINE hasher hash_function() const { return m_table.hash_function(); }
    LEAN_FH_INLINE key_equal key_eq() const { return m_table.key_eq(); }

    LEAN_FH_INLINE void clear() noexcept { m_table.clear(); }
    LEAN_FH_INLINE void reserve(size_type n) { m_table.reserve(n); }
    LEAN_FH_INLINE void rehash(size_type n) { m_table.rehash(n); }

    LEAN_FH_INLINE const_iterator find(Key const & k) const { return m_table.find(k); }
    LEAN_FH_INLINE size_type count(Key const & k) const { return m_table.count(k); }
    LEAN_FH_INLINE bool contains(Key const & k) const { return m_table.contains(k); }

    std::pair<iterator, bool> insert(Key const & k) {
        auto res = m_table.emplace_with_key(k, [&](Key * slot) {
            ::new (static_cast<void *>(slot)) Key(k);
        });
        return {const_iterator(res.first), res.second};
    }

    std::pair<iterator, bool> insert(Key && k) {
        auto res = m_table.emplace_with_key(k, [&](Key * slot) {
            ::new (static_cast<void *>(slot)) Key(std::move(k));
        });
        return {const_iterator(res.first), res.second};
    }

    template <typename InputIt>
    void insert(InputIt first, InputIt last) {
        for (; first != last; ++first) {
            insert(*first);
        }
    }

    void insert(std::initializer_list<Key> init) {
        for (auto const & k : init) {
            insert(k);
        }
    }

    std::pair<iterator, bool> emplace(Key const & k) {
        return insert(k);
    }

    std::pair<iterator, bool> emplace(Key & k) {
        return insert(static_cast<Key const &>(k));
    }

    std::pair<iterator, bool> emplace(Key && k) {
        return insert(std::move(k));
    }

    template <typename... Args>
    std::pair<iterator, bool> emplace(Args &&... args) {
        Key tmp(std::forward<Args>(args)...);
        auto res = m_table.emplace_with_key(tmp, [&](Key * slot) {
            ::new (static_cast<void *>(slot)) Key(std::move(tmp));
        });
        return {const_iterator(res.first), res.second};
    }

    LEAN_FH_INLINE size_type erase(Key const & k) { return m_table.erase(k); }
    LEAN_FH_INLINE iterator erase(const_iterator pos) noexcept { return const_iterator(m_table.erase(pos)); }
};

} // namespace lean
