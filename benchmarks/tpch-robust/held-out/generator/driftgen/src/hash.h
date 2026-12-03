// Counter-based hash H (databases.md). No generator state: every random choice is a pure
// function of (seed, tag id, key components), so the output does not depend on thread count or pass order.
#pragma once
#include <cstdint>
#include <initializer_list>

namespace drift {

// splitmix64 finalizer (64-bit wrap-around arithmetic).
inline uint64_t mix64(uint64_t x) {
    x ^= x >> 30;
    x *= 0xBF58476D1CE4E5B9ULL;
    x ^= x >> 27;
    x *= 0x94D049BB133111EBULL;
    x ^= x >> 31;
    return x;
}

constexpr uint64_t kGolden = 0x9E3779B97F4A7C15ULL;

// Purpose codes. A tag id is purpose * 10000 + table * 100 + column (tables and columns below).
enum Purpose : uint32_t {
    kOrder = 1,     // P2: is the row displaced?
    kOrder2 = 2,    // P2: sort key of the displaced rows
    kGap = 3,       // P3: offset inside the gap of a key
    kSkew = 4,      // P4: Zipf draw of a value
    kRank = 5,      // P4: rank order of a value domain
    kDom = 6,       // P6: block number of a row
    kFan = 7,       // P5: Zipf draw of a parent
    kFanRank = 8,   // P5: rank order of the parent rows
    kFanRank4 = 9,  // P5: rank order of the four suppliers of a part
    kRflag = 10,    // derived l_returnflag: R or A for a line that becomes returned
    kMix = 11,      // mixed set: knob draw (master seed)
    kMixData = 12,  // mixed set: data seed (master seed)
    kBind = 13,     // bindings: seed of a binding (master seed; used by the bindings program)
};

// Table numbers (TPC-H clause 1.4 order) and 1-based column positions.
enum Table : uint32_t { kPart = 1, kSupplier = 2, kPartsupp = 3, kCustomer = 4, kOrders = 5, kLineitem = 6, kNation = 7, kRegion = 8 };

constexpr uint32_t tag_id(uint32_t purpose, uint32_t table = 0, uint32_t column = 0) {
    return purpose * 10000 + table * 100 + column;
}

// H(tag, k1, ..., kn) = mix64(... mix64(mix64(seed + id(tag) * golden) + k1) ... + kn).
// For one key component this is exactly H(tag, k) of databases.md.
class Hasher {
public:
    explicit Hasher(uint64_t seed) : seed_(seed) {}
    uint64_t seed() const { return seed_; }

    uint64_t h(uint32_t id, uint64_t k1) const { return mix64(start(id) + k1); }
    uint64_t h(uint32_t id, uint64_t k1, uint64_t k2) const { return mix64(mix64(start(id) + k1) + k2); }
    uint64_t h(uint32_t id, std::initializer_list<uint64_t> ks) const {
        uint64_t x = start(id);
        for (uint64_t k : ks) x = mix64(x + k);
        return x;
    }
    // u = H / 2^64, a number in [0, 1).
    static double unit(uint64_t hv) { return static_cast<double>(hv >> 11) * 0x1.0p-53; }

private:
    uint64_t start(uint32_t id) const { return mix64(seed_ + static_cast<uint64_t>(id) * kGolden); }
    uint64_t seed_;
};

}  // namespace drift
