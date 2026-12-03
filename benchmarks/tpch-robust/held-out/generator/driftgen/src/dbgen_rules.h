// dbgen rules (kit build.c) that the generator recomputes. Integer cents throughout, truncation as in build.c.
#pragma once
#include <cstdint>

namespace drift {

// p_retailprice of part key p, in cents (rpb_routine).
inline int64_t retail_price(int64_t p) { return 90000 + (p / 10) % 20001 + (p % 1000) * 100; }

// Supplier number s (0..3) of part p (PART_SUPP_BRIDGE); suppliers = 10000 * SF.
inline int64_t part_supplier(int64_t p, int64_t s, int64_t suppliers) {
    return (p + s * (suppliers / 4 + (p - 1) / suppliers)) % suppliers + 1;
}

// One line's contribution to o_totalprice, in cents: truncated twice (mk_order).
inline int64_t line_total(int64_t eprice, int64_t discount, int64_t tax) {
    return ((eprice * (100 - discount)) / 100) * (100 + tax) / 100;
}

constexpr int kShipOffMin = 1, kShipOffMax = 121;      // L_SDTE
constexpr int kCommitOffMin = 30, kCommitOffMax = 90;  // L_CDTE
constexpr int kReceiptOffMin = 1, kReceiptOffMax = 30; // L_RDTE

}  // namespace drift
