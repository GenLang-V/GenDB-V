// In-memory model of one database while driftgen transforms it.
// Each row keeps its input line (a view into the mapped dbgen file) for the columns that pass through unchanged,
// plus typed values for the columns that a drift step may change.
// All keys are kept in dbgen's key space; P3's key mapping is a pure function applied when keys are written.
#pragma once
#include <cstdint>
#include <memory>
#include <string>
#include <vector>

#include "domains.h"
#include "io.h"

namespace drift {

struct Knobs {
    double p2_displaced = 0.0;  // P2: share of displaced rows (0 = base)
    uint32_t p3_gap = 1;        // P3: gap factor g (1 = base)
    double p4_zipf = 0.0;       // P4: Zipf exponent of value frequencies (0 = base, no redraw)
    double p5_zipf = 0.0;       // P5: Zipf exponent over parent rows (0 = base, no redraw)
    uint32_t p6_mult = 1;       // P6: domain multiplier m (1 = base)
};

struct LineView {
    uint64_t offset = 0;  // offset of the line in the mapped input file
    uint32_t length = 0;  // without '\n'
};

struct RegionRow {
    int32_t key = 0;
    std::string name;
    LineView src;  // comment comes from this base row
};

struct NationRow {
    int32_t key = 0;
    std::string name;
    int32_t regionkey = 0;
    LineView src;  // comment comes from this base row
};

struct SupplierRow {
    LineView src;
    int64_t suppkey = 0;
    uint32_t nation = 0;  // nation key (index of the extended nation domain)
};

struct CustomerRow {
    LineView src;
    int64_t custkey = 0;
    uint32_t nation = 0;
    uint32_t segment = 0;
};

struct PartRow {
    LineView src;
    int64_t partkey = 0;
    uint32_t brand = 0;
    uint32_t type = 0;
    uint32_t size = 0;
    uint32_t container = 0;
};

struct PartsuppRow {
    LineView src;
    int64_t partkey = 0;
    int64_t suppkey = 0;
};

struct OrderRow {
    LineView src;
    int64_t okey = 0;          // dbgen order key
    int64_t custkey = 0;
    uint32_t date = 0;         // index of the (extended) order-date domain
    uint32_t priority = 0;
    int64_t totalprice = 0;    // cents
    char status = 'O';         // dbgen rule value F / O / P (letter mapping of P6 applied at output)
};

struct LineRow {
    uint64_t src_offset = 0;
    uint32_t src_length = 0;
    uint32_t orig_order = 0;   // index of the dbgen order of this line (its key is the hash key of the line)
    uint32_t order = 0;        // index of the current order (P5 may move the line)
    uint32_t lnum = 0;         // current l_linenumber
    uint8_t orig_lnum = 0;
    uint8_t quantity = 0;      // 1..50
    uint8_t discount = 0;      // 0..10 (hundredths)
    uint8_t tax = 0;           // 0..8 (hundredths)
    uint8_t ship_off = 0;      // l_shipdate - o_orderdate (dbgen: 1..121)
    uint8_t commit_off = 0;    // l_commitdate - o_orderdate (dbgen: 30..90)
    uint8_t receipt_off = 0;   // l_receiptdate - l_shipdate (dbgen: 1..30)
    char rflag = 'N';          // dbgen rule value R / A / N
    char lstatus = 'O';        // dbgen rule value F / O
    uint16_t shipmode = 0;
    uint16_t shipinstruct = 0;
    int32_t partkey = 0;
    int32_t suppkey = 0;
    int64_t eprice = 0;        // cents
};

// The extended value domains of one database (P6 multiplier m).
struct Domains {
    explicit Domains(uint32_t m)
        : mult(m),
          shipmode(ship_modes(), kWidthShipMode, m),
          shipinstruct(ship_instructs(), kWidthShipInstruct, m),
          priority(order_priorities(), kWidthPriority, m),
          segment(market_segments(), kWidthSegment, m),
          container(containers(), kWidthContainer, m),
          type(m) {}
    uint32_t mult;
    StringDomain shipmode, shipinstruct, priority, segment, container;
    TypeDomain type;
    uint32_t brand_size() const { return 25 * mult; }
    uint32_t size_size() const { return 50 * mult; }
    uint32_t nation_size() const { return 25 * mult; }
    uint32_t date_size() const { return kOrderDays * mult; }
};

struct Database {
    explicit Database(uint32_t m) : dom(m) {}
    int scale = 0;  // SF, from the supplier row count
    Domains dom;
    std::vector<RegionRow> region;
    std::vector<NationRow> nation;
    std::vector<SupplierRow> supplier;
    std::vector<CustomerRow> customer;
    std::vector<PartRow> part;
    std::vector<PartsuppRow> partsupp;
    std::vector<OrderRow> orders;
    std::vector<LineRow> lineitem;
    // Output order of each table: indices into the row vectors (P5 and P2 change them).
    std::vector<uint32_t> out_region, out_nation, out_supplier, out_customer, out_part, out_partsupp, out_orders, out_lineitem;
    // Before step 6, out_lineitem is grouped by order: the lines of order o are
    // out_lineitem[order_line_begin[o] .. order_line_begin[o + 1]).
    std::vector<uint32_t> order_line_begin;
};

}  // namespace drift
