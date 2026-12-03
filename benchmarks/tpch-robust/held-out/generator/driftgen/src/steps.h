// The drift steps in their fixed order:
// (1) domain size P6, (2) value skew P4, (3) fan-out P5, (4) derived columns, (5) key mapping P3, (6) row order P2.
// A step whose knob has its base value does nothing. Step 5 is a pure function of a key (KeyMap), applied when
// keys are written and when step 6 hashes the final keys.
#pragma once
#include "hash.h"
#include "tables.h"

namespace drift {

struct StepContext {
    const Knobs& knobs;
    const Hasher& hash;
    int threads;
};

// P3: f_g(k) = (k - 1) g + 1 + (H("gap", family, k) mod g); identity when g = 1.
class KeyMap {
public:
    KeyMap(uint32_t g, const Hasher& hash) : g_(g), hash_(hash) {}
    int64_t part(int64_t k) const { return map(kPart, k); }
    int64_t supplier(int64_t k) const { return map(kSupplier, k); }
    int64_t customer(int64_t k) const { return map(kCustomer, k); }
    int64_t order(int64_t k) const { return map(kOrders, k); }

private:
    int64_t map(uint32_t family_table, int64_t k) const {
        if (g_ == 1) return k;
        const uint64_t off = hash_.h(tag_id(kGap, family_table, 1), static_cast<uint64_t>(k)) % g_;
        return (k - 1) * static_cast<int64_t>(g_) + 1 + static_cast<int64_t>(off);
    }
    uint32_t g_;
    const Hasher& hash_;
};

void step1_domain_size(Database& db, const StepContext& ctx);
void step2_value_skew(Database& db, const StepContext& ctx);
void step3_fanout(Database& db, const StepContext& ctx);
void step4_derived(Database& db, const StepContext& ctx);
void step6_row_order(Database& db, const StepContext& ctx, const KeyMap& keys);

// Sets the identity output order of every table and the grouping of lines by order. Called after step 1
// (which adds nation and region rows) and before step 2.
void init_output_order(Database& db);

// P6 block number of a row for one column: H("dom", column, key) mod m (0 when m = 1).
inline uint32_t dom_block(const Hasher& hash, uint32_t m, uint32_t table, uint32_t column, uint64_t k1) {
    return m == 1 ? 0 : static_cast<uint32_t>(hash.h(tag_id(kDom, table, column), k1) % m);
}
inline uint32_t dom_block(const Hasher& hash, uint32_t m, uint32_t table, uint32_t column, uint64_t k1, uint64_t k2) {
    return m == 1 ? 0 : static_cast<uint32_t>(hash.h(tag_id(kDom, table, column), k1, k2) % m);
}

// Column positions (1-based, TPC-H order) used in tag ids.
namespace col {
constexpr uint32_t s_nationkey = 4;
constexpr uint32_t c_nationkey = 4, c_mktsegment = 7;
constexpr uint32_t p_brand = 4, p_type = 5, p_size = 6, p_container = 7;
constexpr uint32_t o_custkey = 2, o_orderstatus = 3, o_orderdate = 5, o_orderpriority = 6;
constexpr uint32_t l_orderkey = 1, l_partkey = 2, l_suppkey = 3, l_quantity = 5, l_discount = 7, l_returnflag = 9, l_linestatus = 10,
                   l_shipinstruct = 14, l_shipmode = 15;
constexpr uint32_t ps_suppkey = 2;
}  // namespace col

}  // namespace drift
