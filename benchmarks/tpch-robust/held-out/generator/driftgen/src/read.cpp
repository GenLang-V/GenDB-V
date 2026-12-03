// Reading pass: parses the eight dbgen .tbl files into the in-memory model and checks, row by row, that the
// dbgen rules the generator recomputes (retail price, part suppliers, line prices, line-date offsets, flags,
// o_totalprice, o_orderstatus, key order) reproduce the input exactly. Any mismatch stops the run: driftgen only
// accepts plain dbgen base files.
#include "read.h"

#include <algorithm>
#include <stdexcept>

#include "dates.h"
#include "dbgen_rules.h"
#include "text.h"

namespace drift {

namespace {

[[noreturn]] void fail(const std::string& table, size_t row, const std::string& what) {
    throw std::runtime_error(table + " row " + std::to_string(row + 1) + ": " + what);
}

LineView view_of(const InputFile& f, const char* line, size_t len) {
    return LineView{static_cast<uint64_t>(line - f.data()), static_cast<uint32_t>(len)};
}

template <class Row>
std::function<void(size_t)> resize(std::vector<Row>& rows) {
    return [&rows](size_t n) { rows.resize(n); };
}

void read_region(const InputFile& f, Database& db) {
    for_each_line(f, 1, resize(db.region), [&](size_t row, const char* line, size_t len) {
        Fields x = split_fields(line, len, 3);
        RegionRow& r = db.region[row];
        r.key = static_cast<int32_t>(parse_int(x[0]));
        r.name = std::string(x[1]);
        r.src = view_of(f, line, len);
        if (r.key != static_cast<int32_t>(row)) fail("region", row, "key out of order");
    });
    if (db.region.size() != 5) throw std::runtime_error("region.tbl must have 5 rows");
}

void read_nation(const InputFile& f, Database& db) {
    for_each_line(f, 1, resize(db.nation), [&](size_t row, const char* line, size_t len) {
        Fields x = split_fields(line, len, 4);
        NationRow& r = db.nation[row];
        r.key = static_cast<int32_t>(parse_int(x[0]));
        r.name = std::string(x[1]);
        r.regionkey = static_cast<int32_t>(parse_int(x[2]));
        r.src = view_of(f, line, len);
        if (r.key != static_cast<int32_t>(row)) fail("nation", row, "key out of order");
        if (r.regionkey < 0 || r.regionkey >= 5) fail("nation", row, "bad regionkey");
    });
    if (db.nation.size() != 25) throw std::runtime_error("nation.tbl must have 25 rows");
}

void read_supplier(const InputFile& f, int threads, Database& db) {
    for_each_line(f, threads, resize(db.supplier), [&](size_t row, const char* line, size_t len) {
        Fields x = split_fields(line, len, 7);
        SupplierRow& r = db.supplier[row];
        r.src = view_of(f, line, len);
        r.suppkey = parse_int(x[0]);
        r.nation = static_cast<uint32_t>(parse_int(x[3]));
        if (r.suppkey != static_cast<int64_t>(row) + 1) fail("supplier", row, "key is not the row number");
        if (r.nation >= 25) fail("supplier", row, "bad s_nationkey");
    });
    const size_t n = db.supplier.size();
    if (n == 0 || n % 10000 != 0) throw std::runtime_error("supplier.tbl row count is not 10000 * SF");
    db.scale = static_cast<int>(n / 10000);
}

void read_customer(const InputFile& f, int threads, Database& db) {
    for_each_line(f, threads, resize(db.customer), [&](size_t row, const char* line, size_t len) {
        Fields x = split_fields(line, len, 8);
        CustomerRow& r = db.customer[row];
        r.src = view_of(f, line, len);
        r.custkey = parse_int(x[0]);
        r.nation = static_cast<uint32_t>(parse_int(x[3]));
        r.segment = db.dom.segment.base_index(x[6]);
        if (r.custkey != static_cast<int64_t>(row) + 1) fail("customer", row, "key is not the row number");
        if (r.nation >= 25) fail("customer", row, "bad c_nationkey");
    });
    if (db.customer.size() != 150000ull * static_cast<size_t>(db.scale)) throw std::runtime_error("customer.tbl row count is not 150000 * SF");
}

void read_part(const InputFile& f, int threads, Database& db) {
    for_each_line(f, threads, resize(db.part), [&](size_t row, const char* line, size_t len) {
        Fields x = split_fields(line, len, 9);
        PartRow& r = db.part[row];
        r.src = view_of(f, line, len);
        r.partkey = parse_int(x[0]);
        r.brand = parse_brand(x[3]);
        r.type = db.dom.type.base_index(x[4]);
        const int64_t size = parse_int(x[5]);
        if (size < 1 || size > 50) fail("part", row, "p_size outside 1..50");
        r.size = static_cast<uint32_t>(size - 1);
        r.container = db.dom.container.base_index(x[6]);
        if (r.partkey != static_cast<int64_t>(row) + 1) fail("part", row, "key is not the row number");
        if (x[2] != "Manufacturer#" + std::to_string(brand_mfgr(r.brand))) fail("part", row, "p_mfgr does not match p_brand");
        if (parse_money(x[7]) != retail_price(r.partkey)) fail("part", row, "p_retailprice differs from dbgen's formula");
    });
    if (db.part.size() != 200000ull * static_cast<size_t>(db.scale)) throw std::runtime_error("part.tbl row count is not 200000 * SF");
}

void read_partsupp(const InputFile& f, int threads, Database& db) {
    const int64_t suppliers = 10000LL * db.scale;
    for_each_line(f, threads, resize(db.partsupp), [&](size_t row, const char* line, size_t len) {
        Fields x = split_fields(line, len, 5);
        PartsuppRow& r = db.partsupp[row];
        r.src = view_of(f, line, len);
        r.partkey = parse_int(x[0]);
        r.suppkey = parse_int(x[1]);
        if (r.partkey != static_cast<int64_t>(row / 4) + 1) fail("partsupp", row, "ps_partkey out of order");
        if (r.suppkey != part_supplier(r.partkey, static_cast<int64_t>(row % 4), suppliers))
            fail("partsupp", row, "ps_suppkey differs from dbgen's supplier formula");
    });
    if (db.partsupp.size() != 4 * db.part.size()) throw std::runtime_error("partsupp.tbl row count is not 4 * parts");
}

void read_orders(const InputFile& f, int threads, Database& db) {
    const int32_t last_day = kStartDay + kOrderDays - 1;
    for_each_line(f, threads, resize(db.orders), [&](size_t row, const char* line, size_t len) {
        Fields x = split_fields(line, len, 9);
        OrderRow& r = db.orders[row];
        r.src = view_of(f, line, len);
        r.okey = parse_int(x[0]);
        r.custkey = parse_int(x[1]);
        if (x[2].size() != 1) fail("orders", row, "bad o_orderstatus");
        r.status = x[2][0];
        r.totalprice = parse_money(x[3]);
        if (x[4].size() != 10) fail("orders", row, "bad o_orderdate");
        const int32_t day = parse_date(x[4].data());
        if (day < kStartDay || day > last_day) fail("orders", row, "o_orderdate outside dbgen's 2406 days");
        r.date = static_cast<uint32_t>(day - kStartDay);
        r.priority = db.dom.priority.base_index(x[5]);
        if (r.custkey < 1 || r.custkey > static_cast<int64_t>(db.customer.size())) fail("orders", row, "bad o_custkey");
        if (r.custkey % 3 == 0) fail("orders", row, "o_custkey is a customer that dbgen gives no orders");
    });
    for (size_t i = 1; i < db.orders.size(); ++i)
        if (db.orders[i].okey <= db.orders[i - 1].okey) fail("orders", i, "o_orderkey not increasing");
    if (db.orders.size() != 1500000ull * static_cast<size_t>(db.scale)) throw std::runtime_error("orders.tbl row count is not 1500000 * SF");
}

void read_lineitem(const InputFile& f, int threads, Database& db) {
    const int64_t suppliers = 10000LL * db.scale;
    const auto& orders = db.orders;
    for_each_line(f, threads, resize(db.lineitem), [&](size_t row, const char* line, size_t len) {
        Fields x = split_fields(line, len, 16);
        LineRow& r = db.lineitem[row];
        r.src_offset = static_cast<uint64_t>(line - f.data());
        r.src_length = static_cast<uint32_t>(len);
        const int64_t okey = parse_int(x[0]);
        auto it = std::lower_bound(orders.begin(), orders.end(), okey, [](const OrderRow& o, int64_t k) { return o.okey < k; });
        if (it == orders.end() || it->okey != okey) fail("lineitem", row, "l_orderkey has no order");
        r.orig_order = r.order = static_cast<uint32_t>(it - orders.begin());
        const int64_t partkey = parse_int(x[1]);
        const int64_t suppkey = parse_int(x[2]);
        const int64_t lnum = parse_int(x[3]);
        const int64_t qty = parse_int(x[4]);
        const int64_t eprice = parse_money(x[5]);
        const int64_t disc = parse_money(x[6]);
        const int64_t tax = parse_money(x[7]);
        if (lnum < 1 || lnum > 7) fail("lineitem", row, "l_linenumber outside 1..7");
        if (qty < 1 || qty > 50 || disc < 0 || disc > 10 || tax < 0 || tax > 8) fail("lineitem", row, "value outside dbgen's range");
        if (partkey < 1 || partkey > static_cast<int64_t>(db.part.size())) fail("lineitem", row, "bad l_partkey");
        r.partkey = static_cast<int32_t>(partkey);
        r.suppkey = static_cast<int32_t>(suppkey);
        r.lnum = static_cast<uint32_t>(lnum);
        r.orig_lnum = static_cast<uint8_t>(lnum);
        r.quantity = static_cast<uint8_t>(qty);
        r.discount = static_cast<uint8_t>(disc);
        r.tax = static_cast<uint8_t>(tax);
        r.eprice = eprice;
        if (eprice != qty * retail_price(partkey)) fail("lineitem", row, "l_extendedprice differs from quantity * retail price");
        bool supplier_ok = false;
        for (int s = 0; s < 4; ++s) supplier_ok |= suppkey == part_supplier(partkey, s, suppliers);
        if (!supplier_ok) fail("lineitem", row, "(l_partkey, l_suppkey) is not a dbgen partsupp pair");
        // Dates are kept as dbgen's offsets from the order date.
        const int32_t odate = kStartDay + static_cast<int32_t>(it->date);
        if (x[10].size() != 10 || x[11].size() != 10 || x[12].size() != 10) fail("lineitem", row, "bad date");
        const int32_t sdate = parse_date(x[10].data()), cdate = parse_date(x[11].data()), rdate = parse_date(x[12].data());
        const int ship = sdate - odate, commit = cdate - odate, receipt = rdate - sdate;
        if (ship < kShipOffMin || ship > kShipOffMax || commit < kCommitOffMin || commit > kCommitOffMax || receipt < kReceiptOffMin ||
            receipt > kReceiptOffMax)
            fail("lineitem", row, "line date offsets outside dbgen's ranges");
        r.ship_off = static_cast<uint8_t>(ship);
        r.commit_off = static_cast<uint8_t>(commit);
        r.receipt_off = static_cast<uint8_t>(receipt);
        if (x[8].size() != 1 || x[9].size() != 1) fail("lineitem", row, "bad flag");
        r.rflag = x[8][0];
        r.lstatus = x[9][0];
        const bool returned = rdate <= kCurrentDay;
        if (returned ? (r.rflag != 'R' && r.rflag != 'A') : r.rflag != 'N') fail("lineitem", row, "l_returnflag differs from dbgen's rule");
        if (r.lstatus != (sdate <= kCurrentDay ? 'F' : 'O')) fail("lineitem", row, "l_linestatus differs from dbgen's rule");
        r.shipinstruct = static_cast<uint16_t>(db.dom.shipinstruct.base_index(x[13]));
        r.shipmode = static_cast<uint16_t>(db.dom.shipmode.base_index(x[14]));
    });
    // Lines of an order are adjacent and numbered 1..k.
    const size_t count = db.lineitem.size();
    if (count > 0 && db.lineitem[0].lnum != 1) fail("lineitem", 0, "first line number is not 1");
    for (size_t i = 1; i < count; ++i) {
        const LineRow &a = db.lineitem[i - 1], &b = db.lineitem[i];
        if (b.orig_order == a.orig_order ? b.lnum != a.lnum + 1 : (b.orig_order < a.orig_order || b.lnum != 1))
            fail("lineitem", i, "lines not in (l_orderkey, l_linenumber) order");
    }
    // o_totalprice and o_orderstatus follow dbgen's rules on the order's lines.
    std::vector<uint32_t> first(db.orders.size() + 1, 0);
    for (const LineRow& l : db.lineitem) ++first[l.orig_order + 1];
    for (size_t o = 0; o < db.orders.size(); ++o) {
        if (first[o + 1] == 0) fail("orders", o, "order without lines");
        first[o + 1] += first[o];
    }
    parallel_for(db.orders.size(), threads, 1 << 14, [&](size_t b, size_t e) {
        for (size_t o = b; o < e; ++o) {
            int64_t total = 0;
            uint32_t shipped = 0;
            const uint32_t lines = first[o + 1] - first[o];
            for (uint32_t i = first[o]; i < first[o + 1]; ++i) {
                const LineRow& l = db.lineitem[i];
                total += line_total(l.eprice, l.discount, l.tax);
                shipped += l.lstatus == 'F';
            }
            const char status = shipped == lines ? 'F' : (shipped > 0 ? 'P' : 'O');
            if (total != db.orders[o].totalprice) fail("orders", o, "o_totalprice differs from dbgen's formula");
            if (status != db.orders[o].status) fail("orders", o, "o_orderstatus differs from dbgen's rule");
        }
    });
}

}  // namespace

const char* const kTableNames[8] = {"region", "nation", "supplier", "customer", "part", "partsupp", "orders", "lineitem"};

std::vector<std::unique_ptr<InputFile>> read_database(const std::string& dir, int threads, Database& db) {
    std::vector<std::unique_ptr<InputFile>> files;
    for (const char* t : kTableNames) files.push_back(std::make_unique<InputFile>(dir + "/" + t + ".tbl"));
    read_region(*files[kInRegion], db);
    read_nation(*files[kInNation], db);
    read_supplier(*files[kInSupplier], threads, db);
    read_customer(*files[kInCustomer], threads, db);
    read_part(*files[kInPart], threads, db);
    read_partsupp(*files[kInPartsupp], threads, db);
    read_orders(*files[kInOrders], threads, db);
    read_lineitem(*files[kInLineitem], threads, db);
    return files;
}

}  // namespace drift
