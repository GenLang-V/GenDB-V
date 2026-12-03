#include "write.h"

#include <cstring>
#include <exception>
#include <functional>
#include <thread>

#include "dates.h"
#include "read.h"
#include "text.h"

namespace drift {

namespace {

// "YYYY-MM-DD" for every day from 1992-01-01 to the end of the last P6 block (8 blocks), computed once.
class DateText {
public:
    DateText() : first_(kStartDay), count_(kTotDays * 8 + 400), text_(static_cast<size_t>(count_) * 10) {
        for (int32_t i = 0; i < count_; ++i) format_date(first_ + i, &text_[static_cast<size_t>(i) * 10]);
    }
    void append(std::string& out, int32_t day) const {
        if (day >= first_ && day < first_ + count_) {
            out.append(&text_[static_cast<size_t>(day - first_) * 10], 10);
        } else {
            char buf[10];
            format_date(day, buf);
            out.append(buf, 10);
        }
        out.push_back('|');
    }

private:
    int32_t first_, count_;
    std::vector<char> text_;
};

std::string_view source_line(const InputFile& f, const LineView& v) { return std::string_view(f.data() + v.offset, v.length); }

// The last column of a .tbl line (the comment), without its trailing '|'.
std::string_view last_field(std::string_view line) {
    const size_t end = line.size() - 1;  // the final '|'
    size_t start = end;
    while (start > 0 && line[start - 1] != '|') --start;
    return line.substr(start, end - start);
}

TableOutput write_table(const std::string& out_dir, const char* name, size_t n, int threads,
                        const std::function<void(size_t, std::string&)>& fmt) {
    TableOutput t;
    t.file = std::string(name) + ".tbl";
    OutputFile out(out_dir + "/" + t.file);
    write_rows(out, n, threads, 1 << 15, fmt);
    t.result = out.finish();
    t.rows = n;
    return t;
}

}  // namespace

std::vector<TableOutput> write_database(const Database& db, const std::vector<std::unique_ptr<InputFile>>& inputs,
                                        const std::string& out_dir, const Hasher& h, const KeyMap& km, int threads) {
    const uint32_t m = db.dom.mult;
    const DateText dates;
    std::vector<TableOutput> outputs;

    // lineitem (about 70% of the bytes) is written concurrently with the other seven tables: each file has its
    // own writer thread, so the SHA-256 of lineitem does not wait for the others.
    TableOutput line_out;
    std::exception_ptr line_error;
    std::thread line_thread([&] {
        try {
            const char* lineitem_data = inputs[kInLineitem]->data();
            line_out = write_table(out_dir, "lineitem", db.out_lineitem.size(), threads, [&](size_t i, std::string& out) {
                const LineRow& l = db.lineitem[db.out_lineitem[i]];
                const OrderRow& o = db.orders[l.order];
                const uint64_t orig_okey = static_cast<uint64_t>(db.orders[l.orig_order].okey);
                const int32_t day = order_date_day(o.date);
                const int32_t sdate = day + l.ship_off;
                append_int(out, km.order(o.okey));
                out.push_back('|');
                append_int(out, km.part(l.partkey));
                out.push_back('|');
                append_int(out, km.supplier(l.suppkey));
                out.push_back('|');
                append_int(out, l.lnum);
                out.push_back('|');
                append_int(out, l.quantity);
                out.push_back('|');
                append_money(out, l.eprice);
                out.push_back('|');
                append_money(out, l.discount);
                out.push_back('|');
                append_money(out, l.tax);
                out.push_back('|');
                out.push_back(kReturnFlagTable.letter(l.rflag, dom_block(h, m, kLineitem, col::l_returnflag, orig_okey, l.orig_lnum)));
                out.push_back('|');
                out.push_back(kLineStatusTable.letter(l.lstatus, dom_block(h, m, kLineitem, col::l_linestatus, orig_okey, l.orig_lnum)));
                out.push_back('|');
                dates.append(out, sdate);
                dates.append(out, day + l.commit_off);
                dates.append(out, sdate + l.receipt_off);
                append_field(out, db.dom.shipinstruct.value(l.shipinstruct));
                append_field(out, db.dom.shipmode.value(l.shipmode));
                append_field(out, last_field(std::string_view(lineitem_data + l.src_offset, l.src_length)));
                out.push_back('\n');
            });
        } catch (...) {
            line_error = std::current_exception();
        }
    });

    const InputFile& region_in = *inputs[kInRegion];
    outputs.push_back(write_table(out_dir, "region", db.out_region.size(), threads, [&](size_t i, std::string& out) {
        const RegionRow& r = db.region[db.out_region[i]];
        append_int(out, r.key);
        out.push_back('|');
        append_field(out, r.name);
        append_field(out, split_fields(source_line(region_in, r.src).data(), r.src.length, 3)[2]);
        out.push_back('\n');
    }));

    const InputFile& nation_in = *inputs[kInNation];
    outputs.push_back(write_table(out_dir, "nation", db.out_nation.size(), threads, [&](size_t i, std::string& out) {
        const NationRow& r = db.nation[db.out_nation[i]];
        append_int(out, r.key);
        out.push_back('|');
        append_field(out, r.name);
        append_int(out, r.regionkey);
        out.push_back('|');
        append_field(out, split_fields(source_line(nation_in, r.src).data(), r.src.length, 4)[3]);
        out.push_back('\n');
    }));

    const InputFile& supplier_in = *inputs[kInSupplier];
    outputs.push_back(write_table(out_dir, "supplier", db.out_supplier.size(), threads, [&](size_t i, std::string& out) {
        const SupplierRow& r = db.supplier[db.out_supplier[i]];
        const Fields x = split_fields(source_line(supplier_in, r.src).data(), r.src.length, 7);
        append_int(out, km.supplier(r.suppkey));
        out.push_back('|');
        append_field(out, x[1]);
        append_field(out, x[2]);
        append_int(out, r.nation);
        out.push_back('|');
        append_field(out, x[4]);
        append_field(out, x[5]);
        append_field(out, x[6]);
        out.push_back('\n');
    }));

    const InputFile& customer_in = *inputs[kInCustomer];
    outputs.push_back(write_table(out_dir, "customer", db.out_customer.size(), threads, [&](size_t i, std::string& out) {
        const CustomerRow& r = db.customer[db.out_customer[i]];
        const Fields x = split_fields(source_line(customer_in, r.src).data(), r.src.length, 8);
        append_int(out, km.customer(r.custkey));
        out.push_back('|');
        append_field(out, x[1]);
        append_field(out, x[2]);
        append_int(out, r.nation);
        out.push_back('|');
        append_field(out, x[4]);
        append_field(out, x[5]);
        append_field(out, db.dom.segment.value(r.segment));
        append_field(out, x[7]);
        out.push_back('\n');
    }));

    const InputFile& part_in = *inputs[kInPart];
    outputs.push_back(write_table(out_dir, "part", db.out_part.size(), threads, [&](size_t i, std::string& out) {
        const PartRow& r = db.part[db.out_part[i]];
        const Fields x = split_fields(source_line(part_in, r.src).data(), r.src.length, 9);
        append_int(out, km.part(r.partkey));
        out.push_back('|');
        append_field(out, x[1]);
        out.append("Manufacturer#");
        append_int(out, brand_mfgr(r.brand));
        out.push_back('|');
        append_field(out, brand_string(r.brand));
        append_field(out, db.dom.type.value(r.type));
        append_int(out, size_value(r.size));
        out.push_back('|');
        append_field(out, db.dom.container.value(r.container));
        append_field(out, x[7]);
        append_field(out, x[8]);
        out.push_back('\n');
    }));

    const InputFile& partsupp_in = *inputs[kInPartsupp];
    outputs.push_back(write_table(out_dir, "partsupp", db.out_partsupp.size(), threads, [&](size_t i, std::string& out) {
        const PartsuppRow& r = db.partsupp[db.out_partsupp[i]];
        const Fields x = split_fields(source_line(partsupp_in, r.src).data(), r.src.length, 5);
        append_int(out, km.part(r.partkey));
        out.push_back('|');
        append_int(out, km.supplier(r.suppkey));
        out.push_back('|');
        append_field(out, x[2]);
        append_field(out, x[3]);
        append_field(out, x[4]);
        out.push_back('\n');
    }));

    const InputFile& orders_in = *inputs[kInOrders];
    outputs.push_back(write_table(out_dir, "orders", db.out_orders.size(), threads, [&](size_t i, std::string& out) {
        const OrderRow& r = db.orders[db.out_orders[i]];
        const Fields x = split_fields(source_line(orders_in, r.src).data(), r.src.length, 9);
        append_int(out, km.order(r.okey));
        out.push_back('|');
        append_int(out, km.customer(r.custkey));
        out.push_back('|');
        out.push_back(kOrderStatusTable.letter(r.status, dom_block(h, m, kOrders, col::o_orderstatus, static_cast<uint64_t>(r.okey))));
        out.push_back('|');
        append_money(out, r.totalprice);
        out.push_back('|');
        dates.append(out, order_date_day(r.date));
        append_field(out, db.dom.priority.value(r.priority));
        append_field(out, x[6]);
        append_field(out, x[7]);
        append_field(out, x[8]);
        out.push_back('\n');
    }));

    line_thread.join();
    if (line_error) std::rethrow_exception(line_error);
    outputs.push_back(line_out);
    return outputs;
}

}  // namespace drift
