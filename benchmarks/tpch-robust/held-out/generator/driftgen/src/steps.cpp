#include "steps.h"

#include <algorithm>
#include <numeric>
#include <stdexcept>
#include <thread>

#include "dbgen_rules.h"
#include "io.h"
#include "zipf.h"

namespace drift {

namespace {

// Sorts v with a strict total order; the result does not depend on the thread count.
template <class T, class Less>
void parallel_sort(std::vector<T>& v, int threads, Less less) {
    const size_t n = v.size();
    size_t parts = 1;
    while (parts < static_cast<size_t>(std::max(1, threads)) && n / (parts * 2) >= 100000) parts *= 2;
    std::vector<size_t> bound(parts + 1);
    for (size_t i = 0; i <= parts; ++i) bound[i] = n * i / parts;
    parallel_for(parts, threads, 1, [&](size_t b, size_t e) {
        for (size_t i = b; i < e; ++i) std::sort(v.begin() + bound[i], v.begin() + bound[i + 1], less);
    });
    std::vector<T> tmp(n);
    for (size_t width = 1; width < parts; width *= 2) {
        const size_t merges = parts / (2 * width);
        parallel_for(merges, threads, 1, [&](size_t b, size_t e) {
            for (size_t k = b; k < e; ++k) {
                const size_t lo = bound[2 * k * width], mid = bound[(2 * k + 1) * width], hi = bound[(2 * k + 2) * width];
                std::merge(v.begin() + lo, v.begin() + mid, v.begin() + mid, v.begin() + hi, tmp.begin() + lo, less);
            }
        });
        v.swap(tmp);
    }
}

// Rank order of a domain or parent set: the items sorted by (H(tag, item), item).
std::vector<uint64_t> rank_order(std::vector<uint64_t> items, const Hasher& hash, uint32_t tag, int threads) {
    std::vector<std::pair<uint64_t, uint64_t>> keyed(items.size());
    parallel_for(items.size(), threads, 1 << 16, [&](size_t b, size_t e) {
        for (size_t i = b; i < e; ++i) keyed[i] = {hash.h(tag, items[i]), items[i]};
    });
    parallel_sort(keyed, threads, [](const auto& a, const auto& b) { return a < b; });
    for (size_t i = 0; i < items.size(); ++i) items[i] = keyed[i].second;
    return items;
}

std::vector<uint64_t> iota_items(uint64_t n) {
    std::vector<uint64_t> v(n);
    std::iota(v.begin(), v.end(), 0);
    return v;
}

// P4 redraw of one column: value index = rank_order[zipf rank of u("skew", column, primary key)].
class SkewDraw {
public:
    SkewDraw(const StepContext& ctx, uint32_t table, uint32_t column, uint64_t domain_size)
        : hash_(ctx.hash),
          skew_tag_(tag_id(kSkew, table, column)),
          zipf_(domain_size, ctx.knobs.p4_zipf),
          by_rank_(rank_order(iota_items(domain_size), ctx.hash, tag_id(kRank, table, column), ctx.threads)) {}
    uint32_t draw(uint64_t k) const { return static_cast<uint32_t>(by_rank_[zipf_.rank(Hasher::unit(hash_.h(skew_tag_, k)))]); }
    uint32_t draw(uint64_t k1, uint64_t k2) const {
        return static_cast<uint32_t>(by_rank_[zipf_.rank(Hasher::unit(hash_.h(skew_tag_, k1, k2)))]);
    }

private:
    const Hasher& hash_;
    uint32_t skew_tag_;
    ZipfTable zipf_;
    std::vector<uint64_t> by_rank_;
};

template <class Row, class Fn>
void for_rows(std::vector<Row>& rows, int threads, Fn fn) {
    parallel_for(rows.size(), threads, 1 << 14, [&](size_t b, size_t e) {
        for (size_t i = b; i < e; ++i) fn(rows[i]);
    });
}

// P5 cap (databases.md): an order holds at most kMaxLinesPerOrder lines, so o_totalprice stays inside TPC-H's Decimal range.
// The lines other than line 1 are placed one after the other in dbgen's file order (l_orderkey, l_linenumber of the
// base). A line with drawn rank r goes to the order of the smallest rank r' >= r that holds fewer lines than the cap
// at that moment (so r itself when its order is not full); every order starts with its own line 1. Ranks of full
// orders are skipped with a union-find structure.
constexpr uint32_t kMaxLinesPerOrder = 64000;

void assign_lines_with_cap(Database& db, const std::vector<uint32_t>& drawn_rank, const std::vector<uint32_t>& order_index_by_rank) {
    const uint32_t n = static_cast<uint32_t>(order_index_by_rank.size());
    std::vector<uint32_t> lines_in_order(db.orders.size(), 1);  // the kept line 1 of every order
    std::vector<uint32_t> next_open(n + 1);                     // next_open[r]: a rank >= r whose order may still be open
    std::iota(next_open.begin(), next_open.end(), 0u);
    auto find_open = [&](uint32_t r) {
        while (next_open[r] != r) {
            next_open[r] = next_open[next_open[r]];  // path halving
            r = next_open[r];
        }
        return r;
    };
    for (size_t i = 0; i < db.lineitem.size(); ++i) {
        LineRow& l = db.lineitem[i];
        if (l.orig_lnum == 1) continue;
        const uint32_t r = find_open(drawn_rank[i]);
        if (r == n) throw std::runtime_error("P5: every order at or after the drawn rank is full");
        const uint32_t o = order_index_by_rank[r];
        l.order = o;
        if (++lines_in_order[o] == kMaxLinesPerOrder) next_open[r] = r + 1;
    }
}

}  // namespace

void init_output_order(Database& db) {
    auto identity = [](std::vector<uint32_t>& out, size_t n) {
        out.resize(n);
        std::iota(out.begin(), out.end(), 0u);
    };
    identity(db.out_region, db.region.size());
    identity(db.out_nation, db.nation.size());
    identity(db.out_supplier, db.supplier.size());
    identity(db.out_customer, db.customer.size());
    identity(db.out_part, db.part.size());
    identity(db.out_partsupp, db.partsupp.size());
    identity(db.out_orders, db.orders.size());
    identity(db.out_lineitem, db.lineitem.size());
    db.order_line_begin.assign(db.orders.size() + 1, 0);
    for (const LineRow& l : db.lineitem) ++db.order_line_begin[l.order + 1];
    for (size_t o = 0; o < db.orders.size(); ++o) db.order_line_begin[o + 1] += db.order_line_begin[o];
}

// (1) P6 domain size. Each row gets a block number per column; block j >= 1 gets a new value E(v, j).
void step1_domain_size(Database& db, const StepContext& ctx) {
    const uint32_t m = ctx.knobs.p6_mult;
    if (m == 1) return;
    const Hasher& h = ctx.hash;
    // New regions and nations: keys 5j + r and 25j + k, names E(name, j), comments of the base row.
    const std::vector<RegionRow> base_regions = db.region;
    const std::vector<NationRow> base_nations = db.nation;
    for (uint32_t j = 1; j < m; ++j) {
        for (const RegionRow& r : base_regions)
            db.region.push_back(RegionRow{static_cast<int32_t>(5 * j) + r.key, extend_string(r.name, j, kWidthName), r.src});
        for (const NationRow& n : base_nations)
            db.nation.push_back(NationRow{static_cast<int32_t>(25 * j) + n.key, extend_string(n.name, j, kWidthName),
                                          static_cast<int32_t>(5 * j) + n.regionkey, n.src});
    }
    for_rows(db.customer, ctx.threads, [&](CustomerRow& r) {
        const uint64_t k = static_cast<uint64_t>(r.custkey);
        r.nation += 25 * dom_block(h, m, kCustomer, col::c_nationkey, k);
        r.segment += 5 * dom_block(h, m, kCustomer, col::c_mktsegment, k);
    });
    for_rows(db.supplier, ctx.threads, [&](SupplierRow& r) {
        r.nation += 25 * dom_block(h, m, kSupplier, col::s_nationkey, static_cast<uint64_t>(r.suppkey));
    });
    for_rows(db.part, ctx.threads, [&](PartRow& r) {
        const uint64_t k = static_cast<uint64_t>(r.partkey);
        r.brand += 25 * dom_block(h, m, kPart, col::p_brand, k);
        r.type += 150 * dom_block(h, m, kPart, col::p_type, k);
        r.size += 50 * dom_block(h, m, kPart, col::p_size, k);
        r.container += 40 * dom_block(h, m, kPart, col::p_container, k);
    });
    for_rows(db.orders, ctx.threads, [&](OrderRow& r) {
        const uint64_t k = static_cast<uint64_t>(r.okey);
        r.date += kOrderDays * dom_block(h, m, kOrders, col::o_orderdate, k);
        r.priority += 5 * dom_block(h, m, kOrders, col::o_orderpriority, k);
    });
    for_rows(db.lineitem, ctx.threads, [&](LineRow& r) {
        const uint64_t okey = static_cast<uint64_t>(db.orders[r.orig_order].okey);
        r.shipinstruct = static_cast<uint16_t>(r.shipinstruct + 4 * dom_block(h, m, kLineitem, col::l_shipinstruct, okey, r.orig_lnum));
        r.shipmode = static_cast<uint16_t>(r.shipmode + 7 * dom_block(h, m, kLineitem, col::l_shipmode, okey, r.orig_lnum));
    });
    // The flag letters (l_returnflag, l_linestatus, o_orderstatus) use their own block numbers when written.
}

// (2) P4 value skew. Each listed column is drawn again per row from its (possibly extended) domain by Zipf.
void step2_value_skew(Database& db, const StepContext& ctx) {
    if (ctx.knobs.p4_zipf == 0.0) return;
    const Domains& d = db.dom;
    {
        SkewDraw nation(ctx, kCustomer, col::c_nationkey, d.nation_size());
        SkewDraw segment(ctx, kCustomer, col::c_mktsegment, d.segment.size());
        for_rows(db.customer, ctx.threads, [&](CustomerRow& r) {
            const uint64_t k = static_cast<uint64_t>(r.custkey);
            r.nation = nation.draw(k);
            r.segment = segment.draw(k);
        });
    }
    {
        SkewDraw nation(ctx, kSupplier, col::s_nationkey, d.nation_size());
        for_rows(db.supplier, ctx.threads, [&](SupplierRow& r) { r.nation = nation.draw(static_cast<uint64_t>(r.suppkey)); });
    }
    {
        SkewDraw brand(ctx, kPart, col::p_brand, d.brand_size());
        SkewDraw type(ctx, kPart, col::p_type, d.type.size());
        SkewDraw size(ctx, kPart, col::p_size, d.size_size());
        SkewDraw container(ctx, kPart, col::p_container, d.container.size());
        for_rows(db.part, ctx.threads, [&](PartRow& r) {
            const uint64_t k = static_cast<uint64_t>(r.partkey);
            r.brand = brand.draw(k);  // p_mfgr follows the brand when written
            r.type = type.draw(k);
            r.size = size.draw(k);
            r.container = container.draw(k);
        });
    }
    {
        SkewDraw date(ctx, kOrders, col::o_orderdate, d.date_size());
        SkewDraw priority(ctx, kOrders, col::o_orderpriority, d.priority.size());
        for_rows(db.orders, ctx.threads, [&](OrderRow& r) {
            const uint64_t k = static_cast<uint64_t>(r.okey);
            r.date = date.draw(k);
            r.priority = priority.draw(k);
        });
    }
    {
        SkewDraw quantity(ctx, kLineitem, col::l_quantity, 50);
        SkewDraw discount(ctx, kLineitem, col::l_discount, 11);
        SkewDraw instruct(ctx, kLineitem, col::l_shipinstruct, d.shipinstruct.size());
        SkewDraw mode(ctx, kLineitem, col::l_shipmode, d.shipmode.size());
        for_rows(db.lineitem, ctx.threads, [&](LineRow& r) {
            const uint64_t okey = static_cast<uint64_t>(db.orders[r.orig_order].okey), ln = r.orig_lnum;
            r.quantity = static_cast<uint8_t>(quantity.draw(okey, ln) + 1);
            r.discount = static_cast<uint8_t>(discount.draw(okey, ln));
            r.shipinstruct = static_cast<uint16_t>(instruct.draw(okey, ln));
            r.shipmode = static_cast<uint16_t>(mode.draw(okey, ln));
        });
    }
}

// (3) P5 fan-out. Row counts and mean fan-out stay; parents are drawn by Zipf over a random rank order.
void step3_fanout(Database& db, const StepContext& ctx) {
    const double zf = ctx.knobs.p5_zipf;
    if (zf == 0.0) return;
    const Hasher& h = ctx.hash;
    // orders -> customer: over the customers that have orders in base.
    {
        std::vector<char> has_orders(db.customer.size() + 1, 0);
        for (const OrderRow& o : db.orders) has_orders[static_cast<size_t>(o.custkey)] = 1;
        std::vector<uint64_t> parents;
        for (size_t c = 1; c < has_orders.size(); ++c)
            if (has_orders[c]) parents.push_back(c);
        const std::vector<uint64_t> by_rank = rank_order(parents, h, tag_id(kFanRank, kCustomer, 1), ctx.threads);
        const ZipfTable zipf(by_rank.size(), zf);
        const uint32_t tag = tag_id(kFan, kOrders, col::o_custkey);
        for_rows(db.orders, ctx.threads, [&](OrderRow& o) {
            o.custkey = static_cast<int64_t>(by_rank[zipf.rank(Hasher::unit(h.h(tag, static_cast<uint64_t>(o.okey))))]);
        });
    }
    // lineitem -> orders: every order keeps its line 1; the other lines go to orders drawn by Zipf.
    // lineitem -> partsupp: part by Zipf over all parts, supplier by Zipf over the part's four suppliers.
    {
        // Rank order of the orders by H("fanrank", orders, o_orderkey); order keys increase in db.orders,
        // so the index of a key is found by binary search.
        std::vector<uint64_t> okeys(db.orders.size());
        for (size_t o = 0; o < db.orders.size(); ++o) okeys[o] = static_cast<uint64_t>(db.orders[o].okey);
        const std::vector<uint64_t> okeys_by_rank = rank_order(okeys, h, tag_id(kFanRank, kOrders, 1), ctx.threads);
        std::vector<uint32_t> order_index_by_rank(okeys_by_rank.size());
        parallel_for(okeys_by_rank.size(), ctx.threads, 1 << 16, [&](size_t b, size_t e) {
            for (size_t i = b; i < e; ++i)
                order_index_by_rank[i] = static_cast<uint32_t>(std::lower_bound(okeys.begin(), okeys.end(), okeys_by_rank[i]) - okeys.begin());
        });
        std::vector<uint64_t> partkeys(db.part.size());
        for (size_t p = 0; p < db.part.size(); ++p) partkeys[p] = static_cast<uint64_t>(db.part[p].partkey);
        const std::vector<uint64_t> parts_by_rank = rank_order(partkeys, h, tag_id(kFanRank, kPart, 1), ctx.threads);
        const ZipfTable zipf_orders(order_index_by_rank.size(), zf);
        const ZipfTable zipf_parts(parts_by_rank.size(), zf);
        const ZipfTable zipf_four(4, zf);
        const int64_t suppliers = 10000LL * db.scale;
        const uint32_t tag_order = tag_id(kFan, kLineitem, col::l_orderkey), tag_part = tag_id(kFan, kLineitem, col::l_partkey),
                       tag_supp = tag_id(kFan, kLineitem, col::l_suppkey), tag_four = tag_id(kFanRank4, kPartsupp, col::ps_suppkey);
        // The Zipf rank of each moved line is a pure function of its key (drawn in parallel); the cap is applied after.
        std::vector<uint32_t> drawn_rank(db.lineitem.size(), 0);
        parallel_for(db.lineitem.size(), ctx.threads, 1 << 14, [&](size_t b, size_t e) {
            for (size_t i = b; i < e; ++i) {
                LineRow& l = db.lineitem[i];
                const uint64_t okey = static_cast<uint64_t>(db.orders[l.orig_order].okey), ln = l.orig_lnum;
                if (l.orig_lnum != 1) drawn_rank[i] = static_cast<uint32_t>(zipf_orders.rank(Hasher::unit(h.h(tag_order, okey, ln))));
            }
        });
        assign_lines_with_cap(db, drawn_rank, order_index_by_rank);
        for_rows(db.lineitem, ctx.threads, [&](LineRow& l) {
            const uint64_t okey = static_cast<uint64_t>(db.orders[l.orig_order].okey), ln = l.orig_lnum;
            const uint64_t part = parts_by_rank[zipf_parts.rank(Hasher::unit(h.h(tag_part, okey, ln)))];
            // Per-part rank order of the four supplier numbers 0..3.
            std::pair<uint64_t, uint64_t> slots[4];
            for (uint64_t s = 0; s < 4; ++s) slots[s] = {h.h(tag_four, part, s), s};
            std::sort(slots, slots + 4);
            const uint64_t slot = slots[zipf_four.rank(Hasher::unit(h.h(tag_supp, okey, ln)))].second;
            l.partkey = static_cast<int32_t>(part);
            l.suppkey = static_cast<int32_t>(part_supplier(static_cast<int64_t>(part), static_cast<int64_t>(slot), suppliers));
        });
    }
    // Group the lines by their new order (stable: lines keep their dbgen file order inside an order) and renumber.
    std::vector<uint32_t>& begin = db.order_line_begin;
    begin.assign(db.orders.size() + 1, 0);
    for (const LineRow& l : db.lineitem) ++begin[l.order + 1];
    for (size_t o = 0; o < db.orders.size(); ++o) begin[o + 1] += begin[o];
    std::vector<uint32_t> fill(begin.begin(), begin.end() - 1);
    for (uint32_t i = 0; i < db.lineitem.size(); ++i) {
        LineRow& l = db.lineitem[i];
        const uint32_t pos = fill[l.order]++;
        db.out_lineitem[pos] = i;
        l.lnum = pos - begin[l.order] + 1;
    }
}

// (4) Derived columns by dbgen's rules: line dates (dbgen's offsets from the order date), l_returnflag,
// l_linestatus, l_extendedprice, o_totalprice, o_orderstatus. A P6 time block j shifts CURRENTDATE by 2557 j days.
void step4_derived(Database& db, const StepContext& ctx) {
    const Hasher& h = ctx.hash;
    const uint32_t tag_rflag = tag_id(kRflag, kLineitem, col::l_returnflag);
    parallel_for(db.orders.size(), ctx.threads, 1 << 12, [&](size_t b, size_t e) {
        for (size_t o = b; o < e; ++o) {
            OrderRow& order = db.orders[o];
            const int32_t day = order_date_day(order.date);
            const int32_t current = kCurrentDay + kTotDays * static_cast<int32_t>(order_date_block(order.date));
            int64_t total = 0;
            uint32_t shipped = 0;
            const uint32_t first = db.order_line_begin[o], last = db.order_line_begin[o + 1];
            for (uint32_t i = first; i < last; ++i) {
                LineRow& l = db.lineitem[db.out_lineitem[i]];
                const int32_t sdate = day + l.ship_off, rdate = sdate + l.receipt_off;
                if (rdate <= current) {
                    if (l.rflag == 'N') {  // newly returned: dbgen picks R or A with equal weight
                        const uint64_t okey = static_cast<uint64_t>(db.orders[l.orig_order].okey);
                        l.rflag = (h.h(tag_rflag, okey, l.orig_lnum) >> 63) ? 'A' : 'R';
                    }
                } else {
                    l.rflag = 'N';
                }
                l.lstatus = sdate <= current ? 'F' : 'O';
                l.eprice = static_cast<int64_t>(l.quantity) * retail_price(l.partkey);
                total += line_total(l.eprice, l.discount, l.tax);
                shipped += l.lstatus == 'F';
            }
            order.totalprice = total;
            order.status = shipped == last - first ? 'F' : (shipped > 0 ? 'P' : 'O');
        }
    });
}

namespace {

// Final primary key of a row: one or two columns.
struct Key {
    uint64_t k1, k2;
    int arity;
};

// P2 for one table. keys(i) gives the final primary key of row i as (k1, k2) and the key arity.
// A row is displaced when u("order", table, key) < p; displaced rows move to the end, sorted by H("order2", table, key).
template <class KeyFn>
void displace_rows(std::vector<uint32_t>& out, uint32_t table, double p, const Hasher& h, int threads, KeyFn keys) {
    const uint32_t tag1 = tag_id(kOrder, table, 0), tag2 = tag_id(kOrder2, table, 0);
    auto hash_of = [&](uint32_t tag, uint32_t row) {
        const auto k = keys(row);
        return k.arity == 1 ? h.h(tag, k.k1) : h.h(tag, k.k1, k.k2);
    };
    std::vector<char> displaced(out.size());
    parallel_for(out.size(), threads, 1 << 14, [&](size_t b, size_t e) {
        for (size_t i = b; i < e; ++i) displaced[i] = Hasher::unit(hash_of(tag1, out[i])) < p;
    });
    std::vector<uint32_t> kept;
    std::vector<std::pair<uint64_t, uint32_t>> moved;
    kept.reserve(out.size());
    for (size_t i = 0; i < out.size(); ++i) {
        if (displaced[i])
            moved.emplace_back(0, out[i]);
        else
            kept.push_back(out[i]);
    }
    parallel_for(moved.size(), threads, 1 << 14, [&](size_t b, size_t e) {
        for (size_t i = b; i < e; ++i) moved[i].first = hash_of(tag2, moved[i].second);
    });
    parallel_sort(moved, threads, [&](const std::pair<uint64_t, uint32_t>& a, const std::pair<uint64_t, uint32_t>& b) {
        if (a.first != b.first) return a.first < b.first;
        const auto ka = keys(a.second), kb = keys(b.second);  // equal hashes: order by the key itself
        return ka.k1 != kb.k1 ? ka.k1 < kb.k1 : ka.k2 < kb.k2;
    });
    out = std::move(kept);
    for (const auto& m : moved) out.push_back(m.second);
}

}  // namespace

// (6) P2 row order, on the final keys (after the key mapping of step 5).
void step6_row_order(Database& db, const StepContext& ctx, const KeyMap& km) {
    const double p = ctx.knobs.p2_displaced;
    if (p == 0.0) return;
    const Hasher& h = ctx.hash;
    const int t = ctx.threads;
    auto one = [](int64_t k) { return Key{static_cast<uint64_t>(k), 0, 1}; };
    displace_rows(db.out_region, kRegion, p, h, t, [&](uint32_t i) { return one(db.region[i].key); });
    displace_rows(db.out_nation, kNation, p, h, t, [&](uint32_t i) { return one(db.nation[i].key); });
    displace_rows(db.out_supplier, kSupplier, p, h, t, [&](uint32_t i) { return one(km.supplier(db.supplier[i].suppkey)); });
    displace_rows(db.out_customer, kCustomer, p, h, t, [&](uint32_t i) { return one(km.customer(db.customer[i].custkey)); });
    displace_rows(db.out_part, kPart, p, h, t, [&](uint32_t i) { return one(km.part(db.part[i].partkey)); });
    displace_rows(db.out_partsupp, kPartsupp, p, h, t, [&](uint32_t i) {
        const PartsuppRow& r = db.partsupp[i];
        return Key{static_cast<uint64_t>(km.part(r.partkey)), static_cast<uint64_t>(km.supplier(r.suppkey)), 2};
    });
    displace_rows(db.out_orders, kOrders, p, h, t, [&](uint32_t i) { return one(km.order(db.orders[i].okey)); });
    displace_rows(db.out_lineitem, kLineitem, p, h, t, [&](uint32_t i) {
        const LineRow& l = db.lineitem[i];
        return Key{static_cast<uint64_t>(km.order(db.orders[l.order].okey)), l.lnum, 2};
    });
}

}  // namespace drift
