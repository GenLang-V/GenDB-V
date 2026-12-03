// Value domains of the columns that P4 (skew) and P6 (domain size) change.
// Base value sets are those of TPC-H clause 4.2.2.13 / the kit's dists.dss, in dists.dss order.
// A value of an extended domain (P6 multiplier m) has index j * d + i: block j (0..m-1), base value i (0..d-1).
#pragma once
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "dates.h"

namespace drift {

// P6 string extension E(v, j): the first W - 1 characters of v (all of v when shorter), then the digit j + 1.
inline std::string extend_string(const std::string& v, uint32_t j, size_t width) {
    if (j == 0) return v;
    if (j + 1 > 9) throw std::runtime_error("P6 block number above 8");
    std::string head = v.size() > width - 1 ? v.substr(0, width - 1) : v;
    return head + static_cast<char>('0' + j + 1);
}

// A string domain: base values, declared width, multiplier m; values() lists all d * m strings by index.
class StringDomain {
public:
    StringDomain(std::vector<std::string> base, size_t width, uint32_t m) : base_(std::move(base)), width_(width), m_(m) {
        for (uint32_t j = 0; j < m_; ++j)
            for (const auto& v : base_) values_.push_back(extend_string(v, j, width_));
        for (uint32_t i = 0; i < base_.size(); ++i) base_index_.emplace(base_[i], i);
    }
    StringDomain(const StringDomain&) = delete;  // base_index_ holds views into base_
    StringDomain& operator=(const StringDomain&) = delete;
    uint32_t base_size() const { return static_cast<uint32_t>(base_.size()); }
    uint32_t size() const { return static_cast<uint32_t>(values_.size()); }
    const std::string& value(uint32_t index) const { return values_[index]; }
    // Index of a base (dbgen) value; throws if the input holds a value outside dbgen's set.
    uint32_t base_index(std::string_view v) const {
        auto it = base_index_.find(v);
        if (it == base_index_.end()) throw std::runtime_error("value outside dbgen's set: " + std::string(v));
        return it->second;
    }

private:
    std::vector<std::string> base_;
    size_t width_;
    uint32_t m_;
    std::vector<std::string> values_;
    std::unordered_map<std::string_view, uint32_t> base_index_;  // keys point into base_
};

inline std::vector<std::string> ship_modes() { return {"REG AIR", "AIR", "RAIL", "TRUCK", "MAIL", "FOB", "SHIP"}; }
inline std::vector<std::string> ship_instructs() { return {"DELIVER IN PERSON", "COLLECT COD", "TAKE BACK RETURN", "NONE"}; }
inline std::vector<std::string> order_priorities() { return {"1-URGENT", "2-HIGH", "3-MEDIUM", "4-NOT SPECIFIED", "5-LOW"}; }
inline std::vector<std::string> market_segments() { return {"AUTOMOBILE", "BUILDING", "FURNITURE", "HOUSEHOLD", "MACHINERY"}; }
inline std::vector<std::string> containers() {
    std::vector<std::string> out;
    for (const char* size : {"SM", "LG", "MED", "JUMBO", "WRAP"})
        for (const char* kind : {"CASE", "BOX", "BAG", "JAR", "PACK", "PKG", "CAN", "DRUM"})
            out.push_back(std::string(size) + " " + kind);
    return out;
}
inline const std::vector<std::string>& type_syllable1() {
    static const std::vector<std::string> v{"STANDARD", "SMALL", "MEDIUM", "LARGE", "ECONOMY", "PROMO"};
    return v;
}
inline const std::vector<std::string>& type_syllable2() {
    static const std::vector<std::string> v{"ANODIZED", "BURNISHED", "PLATED", "POLISHED", "BRUSHED"};
    return v;
}
inline const std::vector<std::string>& type_syllable3() {
    static const std::vector<std::string> v{"TIN", "NICKEL", "BRASS", "STEEL", "COPPER"};
    return v;
}

// Declared widths (kit dss.ddl) used by E(v, j).
constexpr size_t kWidthShipMode = 10, kWidthShipInstruct = 25, kWidthPriority = 15, kWidthSegment = 10,
                 kWidthContainer = 10, kWidthSyllable3 = 6, kWidthName = 25;

// p_type: 150 * m values. Base index i = (s1 * 5 + s2) * 5 + s3; P6 extends only the third syllable.
class TypeDomain {
public:
    explicit TypeDomain(uint32_t m) : m_(m) {
        for (uint32_t j = 0; j < m; ++j)
            for (const auto& a : type_syllable1())
                for (const auto& b : type_syllable2())
                    for (const auto& c : type_syllable3()) values_.push_back(a + " " + b + " " + extend_string(c, j, kWidthSyllable3));
        for (uint32_t i = 0; i < 150; ++i) base_index_.emplace(values_[i], i);
    }
    TypeDomain(const TypeDomain&) = delete;  // base_index_ holds views into values_
    TypeDomain& operator=(const TypeDomain&) = delete;
    uint32_t base_size() const { return 150; }
    uint32_t size() const { return static_cast<uint32_t>(values_.size()); }
    const std::string& value(uint32_t index) const { return values_[index]; }
    uint32_t base_index(std::string_view v) const {
        auto it = base_index_.find(v);
        if (it == base_index_.end()) throw std::runtime_error("p_type outside dbgen's set: " + std::string(v));
        return it->second;
    }

private:
    uint32_t m_;
    std::vector<std::string> values_;
    std::unordered_map<std::string_view, uint32_t> base_index_;
};

// p_brand Brand#MN: base index i = (M - 1) * 5 + (N - 1); block j keeps M and uses N + 5j (1..5m).
// p_mfgr is Manufacturer#M of the brand.
inline uint32_t brand_mfgr(uint32_t index) { return (index % 25) / 5 + 1; }
inline std::string brand_string(uint32_t index) {
    const uint32_t j = index / 25, i = index % 25;
    return "Brand#" + std::to_string(i / 5 + 1) + std::to_string(i % 5 + 1 + 5 * j);
}
inline uint32_t parse_brand(std::string_view v) {
    if (v.size() != 8 || v.substr(0, 6) != "Brand#") throw std::runtime_error("bad p_brand: " + std::string(v));
    const int mfgr = v[6] - '0', n = v[7] - '0';
    if (mfgr < 1 || mfgr > 5 || n < 1 || n > 5) throw std::runtime_error("bad p_brand: " + std::string(v));
    return static_cast<uint32_t>((mfgr - 1) * 5 + (n - 1));
}

// p_size: base index s - 1 (s = 1..50); block j gives s + 50j.
inline uint32_t size_value(uint32_t index) { return index + 1; }

// o_orderdate: base index i = day - 1992-01-01 (0..2405); block j adds 2557 * j days.
inline int32_t order_date_day(uint32_t index) {
    return kStartDay + static_cast<int32_t>(index % kOrderDays) + kTotDays * static_cast<int32_t>(index / kOrderDays);
}
inline uint32_t order_date_block(uint32_t index) { return index / kOrderDays; }

// One-letter flags under P6: one row of eight letters per dbgen value, column j = block number.
// The dbgen rule (returned / shipped / open) decides the row; column 0 is dbgen's own letter.
struct FlagTable {
    const char* rows[3];  // one 8-letter row per dbgen value
    char dbgen[3];        // dbgen value of each row
    int count;
    char letter(char dbgen_value, uint32_t j) const {
        for (int r = 0; r < count; ++r)
            if (dbgen[r] == dbgen_value) return rows[r][j];
        throw std::runtime_error(std::string("flag value outside dbgen's set: ") + dbgen_value);
    }
};
inline const FlagTable kReturnFlagTable{{"RBCDEGHI", "AJKLMPQS", "NTUVWXYZ"}, {'R', 'A', 'N'}, 3};
inline const FlagTable kLineStatusTable{{"FBCDEGHI", "OJKLMPQS", nullptr}, {'F', 'O', 0}, 2};
inline const FlagTable kOrderStatusTable{{"FBCDEGHI", "OJKLMQST", "PUVWXYZA"}, {'F', 'O', 'P'}, 3};

}  // namespace drift
