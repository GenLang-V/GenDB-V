#include "stats.h"

#include <algorithm>
#include <atomic>
#include <climits>
#include <mutex>

#include "dates.h"
#include "io.h"
#include "json.h"

namespace drift {

namespace {

// Writes {"value": count, ...} for the values with a nonzero count, in domain index order.
template <class NameFn>
std::string freq_object(const std::vector<uint64_t>& counts, NameFn name) {
    std::string s = "{";
    bool first = true;
    for (size_t i = 0; i < counts.size(); ++i) {
        if (counts[i] == 0) continue;
        if (!first) s += ", ";
        first = false;
        s += json_string(name(i)) + ": " + std::to_string(counts[i]);
    }
    return s + "}";
}

struct MinMax {
    int64_t lo = INT64_MAX, hi = INT64_MIN;
    void add(int64_t v) {
        lo = std::min(lo, v);
        hi = std::max(hi, v);
    }
    void merge(const MinMax& o) {
        lo = std::min(lo, o.lo);
        hi = std::max(hi, o.hi);
    }
};

std::string date_span(const MinMax& m) {
    return "{\"min\": " + json_string(date_string(static_cast<int32_t>(m.lo))) + ", \"max\": " + json_string(date_string(static_cast<int32_t>(m.hi))) + "}";
}

}  // namespace

std::string binding_stats_json(const Database& db, int threads) {
    const Domains& d = db.dom;
    std::vector<uint64_t> segment(d.segment.size()), c_nation(d.nation_size()), s_nation(d.nation_size()), size(d.size_size()),
        type(d.type.size()), brand(d.brand_size()), container(d.container.size()), shipmode(d.shipmode.size());
    for (const CustomerRow& r : db.customer) {
        ++segment[r.segment];
        ++c_nation[r.nation];
    }
    for (const SupplierRow& r : db.supplier) ++s_nation[r.nation];
    for (const PartRow& r : db.part) {
        ++size[r.size];
        ++type[r.type];
        ++brand[r.brand];
        ++container[r.container];
    }
    MinMax odate;
    for (const OrderRow& o : db.orders) odate.add(order_date_day(o.date));

    // Line facts in parallel: ship mode counts, date spans, quantity range, per-order quantity sums.
    std::mutex mu;
    MinMax sdate, cdate, rdate, qty, disc;
    std::vector<int64_t> order_qty(db.orders.size(), 0);
    parallel_for(db.orders.size(), threads, 1 << 12, [&](size_t b, size_t e) {
        std::vector<uint64_t> mode_local(shipmode.size(), 0);
        MinMax s, c, r, q, dc;
        for (size_t o = b; o < e; ++o) {
            const int32_t day = order_date_day(db.orders[o].date);
            int64_t sum = 0;
            for (uint32_t i = db.order_line_begin[o]; i < db.order_line_begin[o + 1]; ++i) {
                const LineRow& l = db.lineitem[db.out_lineitem[i]];
                ++mode_local[l.shipmode];
                s.add(day + l.ship_off);
                c.add(day + l.commit_off);
                r.add(day + l.ship_off + l.receipt_off);
                q.add(l.quantity);
                dc.add(l.discount);
                sum += l.quantity;
            }
            order_qty[o] = sum;
        }
        std::lock_guard<std::mutex> lock(mu);
        for (size_t i = 0; i < mode_local.size(); ++i) shipmode[i] += mode_local[i];
        sdate.merge(s);
        cdate.merge(c);
        rdate.merge(r);
        qty.merge(q);
        disc.merge(dc);
    });
    std::vector<int64_t> sorted = order_qty;
    const size_t mid = (sorted.size() - 1) / 2;  // lower median
    std::nth_element(sorted.begin(), sorted.begin() + static_cast<long>(mid), sorted.end());
    const int64_t median_sum = sorted[mid];
    const int64_t max_sum = *std::max_element(order_qty.begin(), order_qty.end());

    std::string nations = "[";
    for (size_t i = 0; i < db.nation.size(); ++i) {
        const NationRow& n = db.nation[i];
        if (i) nations += ", ";
        nations += "{\"key\": " + std::to_string(n.key) + ", \"name\": " + json_string(n.name) + ", \"regionkey\": " + std::to_string(n.regionkey) + "}";
    }
    nations += "]";
    std::string regions = "[";
    for (size_t i = 0; i < db.region.size(); ++i) {
        const RegionRow& r = db.region[i];
        if (i) regions += ", ";
        regions += "{\"key\": " + std::to_string(r.key) + ", \"name\": " + json_string(r.name) + "}";
    }
    regions += "]";

    std::string s = "{\n";
    s += "  \"scale_factor\": " + std::to_string(db.scale) + ",\n";
    s += "  \"nations\": " + nations + ",\n";
    s += "  \"regions\": " + regions + ",\n";
    s += "  \"frequencies\": {\n";
    s += "    \"c_mktsegment\": " + freq_object(segment, [&](size_t i) { return d.segment.value(static_cast<uint32_t>(i)); }) + ",\n";
    s += "    \"c_nationkey\": " + freq_object(c_nation, [](size_t i) { return std::to_string(i); }) + ",\n";
    s += "    \"s_nationkey\": " + freq_object(s_nation, [](size_t i) { return std::to_string(i); }) + ",\n";
    s += "    \"p_size\": " + freq_object(size, [](size_t i) { return std::to_string(size_value(static_cast<uint32_t>(i))); }) + ",\n";
    s += "    \"p_type\": " + freq_object(type, [&](size_t i) { return d.type.value(static_cast<uint32_t>(i)); }) + ",\n";
    s += "    \"p_brand\": " + freq_object(brand, [](size_t i) { return brand_string(static_cast<uint32_t>(i)); }) + ",\n";
    s += "    \"p_container\": " + freq_object(container, [&](size_t i) { return d.container.value(static_cast<uint32_t>(i)); }) + ",\n";
    s += "    \"l_shipmode\": " + freq_object(shipmode, [&](size_t i) { return d.shipmode.value(static_cast<uint32_t>(i)); }) + "\n";
    s += "  },\n";
    s += "  \"o_orderdate\": " + date_span(odate) + ",\n";
    s += "  \"l_shipdate\": " + date_span(sdate) + ",\n";
    s += "  \"l_commitdate\": " + date_span(cdate) + ",\n";
    s += "  \"l_receiptdate\": " + date_span(rdate) + ",\n";
    s += "  \"l_quantity\": {\"min\": " + std::to_string(qty.lo) + ", \"max\": " + std::to_string(qty.hi) + "},\n";
    s += "  \"l_discount_hundredths\": {\"min\": " + std::to_string(disc.lo) + ", \"max\": " + std::to_string(disc.hi) + "},\n";
    s += "  \"order_quantity_sum\": {\"median\": " + std::to_string(median_sum) + ", \"max\": " + std::to_string(max_sum) + "}\n";
    s += "}\n";
    return s;
}

}  // namespace drift
