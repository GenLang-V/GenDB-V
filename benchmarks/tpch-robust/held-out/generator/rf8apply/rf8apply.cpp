// rf8apply: the refreshed state "RF8": the SF10 base after the official refresh pairs
// RF1 then RF2 for sets 1..N, applied in order (TPC-H clauses 2.6, 2.7). The refresh data come only from dbgen -U N:
// orders.tbl.u<k> and lineitem.tbl.u<k> (RF1 inserts), delete.<k> (RF2: order keys whose order and lines are deleted).
//
//   rf8apply --base DIR --refresh DIR --sets N --out DIR
//
// Writes the eight .tbl files of the final state to --out: orders and lineitem as the base rows that remain plus the
// inserted rows that remain, merged in key order ((l_orderkey, l_linenumber) for lineitem), so the files keep dbgen's
// order; the other six tables are copied unchanged. Writes manifest.json with the SHA-256 of every input and output
// file (computed while reading and writing) and the row counts.
#include <sys/resource.h>

#include <algorithm>
#include <chrono>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "../driftgen/src/io.h"
#include "../driftgen/src/json.h"

using namespace drift;

namespace {

int64_t leading_key(std::string_view line) {
    int64_t v = 0;
    size_t i = 0;
    for (; i < line.size() && line[i] != '|'; ++i) {
        if (line[i] < '0' || line[i] > '9') throw std::runtime_error("bad key in line: " + std::string(line));
        v = v * 10 + (line[i] - '0');
    }
    if (i == 0 || i == line.size()) throw std::runtime_error("bad line: " + std::string(line));
    return v;
}

int64_t second_key(std::string_view line) {
    size_t p = line.find('|');
    size_t q = line.find('|', p + 1);
    q = line.find('|', q + 1);  // l_linenumber is the fourth column
    size_t r = line.find('|', q + 1);
    int64_t v = 0;
    for (size_t i = q + 1; i < r; ++i) v = v * 10 + (line[i] - '0');
    return v;
}

std::vector<std::string_view> lines_of(const InputFile& f) {
    std::vector<std::string_view> out;
    const char* p = f.data();
    const char* end = p + f.size();
    while (p < end) {
        const char* nl = static_cast<const char*>(std::memchr(p, '\n', static_cast<size_t>(end - p)));
        if (!nl) throw std::runtime_error(f.path() + " does not end with a newline");
        out.emplace_back(p, static_cast<size_t>(nl - p));
        p = nl + 1;
    }
    return out;
}

// Buffered writer on top of OutputFile.
class Writer {
public:
    explicit Writer(const std::string& path) : out_(path) { buf_.reserve(kBlock + 4096); }
    void line(std::string_view l) {
        buf_.append(l.data(), l.size());
        buf_.push_back('\n');
        ++rows_;
        if (buf_.size() >= kBlock) flush();
    }
    void bytes(const char* p, size_t n) {
        flush();
        for (size_t off = 0; off < n; off += kBlock) out_.push(std::string(p + off, std::min(kBlock, n - off)));
    }
    OutputResult finish() {
        flush();
        return out_.finish();
    }
    uint64_t rows() const { return rows_; }
    void add_rows(uint64_t n) { rows_ += n; }

private:
    void flush() {
        if (!buf_.empty()) out_.push(std::move(buf_));
        buf_ = std::string();
        buf_.reserve(kBlock + 4096);
    }
    static constexpr size_t kBlock = 1 << 23;
    OutputFile out_;
    std::string buf_;
    uint64_t rows_ = 0;
};

struct FileRecord {
    std::string sha256;
    uint64_t bytes = 0, rows = 0;
};

std::string record_json(const std::map<std::string, FileRecord>& m) {
    std::string s = "{\n";
    size_t i = 0;
    for (const auto& [name, r] : m)
        s += "    " + json_string(name) + ": {\"sha256\": " + json_string(r.sha256) + ", \"bytes\": " + std::to_string(r.bytes) +
             ", \"rows\": " + std::to_string(r.rows) + "}" + (++i < m.size() ? ",\n" : "\n");
    return s + "  }";
}

uint64_t count_lines(const InputFile& f) { return static_cast<uint64_t>(std::count(f.data(), f.data() + f.size(), '\n')); }

}  // namespace

int main(int argc, char** argv) {
    try {
        std::string base, refresh, out;
        int sets = 0;
        for (int i = 1; i + 1 < argc; i += 2) {
            std::string a = argv[i], v = argv[i + 1];
            if (a == "--base") base = v;
            else if (a == "--refresh") refresh = v;
            else if (a == "--sets") sets = std::stoi(v);
            else if (a == "--out") out = v;
            else throw std::runtime_error("unknown argument " + a);
        }
        if (base.empty() || refresh.empty() || out.empty() || sets < 1)
            throw std::runtime_error("usage: rf8apply --base DIR --refresh DIR --sets N --out DIR");
        const auto t0 = std::chrono::steady_clock::now();
        std::map<std::string, FileRecord> inputs, outputs;

        // Apply the pairs in order to the set of present order keys: inserted orders (with their lines) and deleted keys.
        std::map<int64_t, std::string_view> inserted_orders;                  // key -> line
        std::map<std::pair<int64_t, int64_t>, std::string_view> inserted_lines;  // (key, line number) -> line
        std::unordered_set<int64_t> deleted_base;
        std::vector<std::unique_ptr<InputFile>> refresh_files;
        InputFile base_orders(base + "/orders.tbl");
        std::vector<std::string_view> base_order_lines = lines_of(base_orders);
        std::vector<int64_t> base_keys(base_order_lines.size());
        for (size_t i = 0; i < base_order_lines.size(); ++i) base_keys[i] = leading_key(base_order_lines[i]);
        if (!std::is_sorted(base_keys.begin(), base_keys.end())) throw std::runtime_error("base orders.tbl not in key order");
        auto in_base = [&](int64_t k) { return std::binary_search(base_keys.begin(), base_keys.end(), k); };
        uint64_t rf1_orders = 0, rf1_lines = 0, rf2_orders = 0, rf2_base = 0, rf2_inserted = 0;
        for (int k = 1; k <= sets; ++k) {
            const std::string o_name = "orders.tbl.u" + std::to_string(k), l_name = "lineitem.tbl.u" + std::to_string(k),
                              d_name = "delete." + std::to_string(k);
            refresh_files.push_back(std::make_unique<InputFile>(refresh + "/" + o_name));
            const InputFile& of = *refresh_files.back();
            refresh_files.push_back(std::make_unique<InputFile>(refresh + "/" + l_name));
            const InputFile& lf = *refresh_files.back();
            refresh_files.push_back(std::make_unique<InputFile>(refresh + "/" + d_name));
            const InputFile& df = *refresh_files.back();
            // RF1: insert the new orders and their lines.
            for (std::string_view l : lines_of(of)) {
                const int64_t key = leading_key(l);
                if (in_base(key) && !deleted_base.count(key)) throw std::runtime_error("RF1 key already present: " + std::to_string(key));
                if (!inserted_orders.emplace(key, l).second) throw std::runtime_error("RF1 key inserted twice: " + std::to_string(key));
                ++rf1_orders;
            }
            for (std::string_view l : lines_of(lf)) {
                const int64_t key = leading_key(l);
                if (!inserted_orders.count(key)) throw std::runtime_error("RF1 line without its order: " + std::to_string(key));
                if (!inserted_lines.emplace(std::make_pair(key, second_key(l)), l).second) throw std::runtime_error("RF1 line inserted twice");
                ++rf1_lines;
            }
            // RF2: delete the listed orders and all their lines.
            for (std::string_view l : lines_of(df)) {
                const int64_t key = leading_key(l);
                if (inserted_orders.erase(key)) {
                    inserted_lines.erase(inserted_lines.lower_bound({key, 0}), inserted_lines.lower_bound({key + 1, 0}));
                    ++rf2_inserted;
                } else if (in_base(key) && deleted_base.insert(key).second) {
                    ++rf2_base;
                } else {
                    throw std::runtime_error("RF2 key not present: " + std::to_string(key));
                }
                ++rf2_orders;
            }
        }
        for (const auto& f : refresh_files) {
            const std::string name = f->path().substr(f->path().rfind('/') + 1);
            inputs["refresh/" + name] = FileRecord{f->sha256(), f->size(), count_lines(*f)};
        }

        // orders.tbl: merge remaining base orders with remaining inserted orders, by key.
        {
            Writer w(out + "/orders.tbl");
            auto ins = inserted_orders.begin();
            for (size_t i = 0; i < base_order_lines.size(); ++i) {
                while (ins != inserted_orders.end() && ins->first < base_keys[i]) w.line((ins++)->second);
                if (!deleted_base.count(base_keys[i])) w.line(base_order_lines[i]);
            }
            while (ins != inserted_orders.end()) w.line((ins++)->second);
            const uint64_t rows = w.rows();
            OutputResult r = w.finish();
            outputs["orders.tbl"] = FileRecord{r.sha256, r.bytes, rows};
            inputs["base/orders.tbl"] = FileRecord{base_orders.sha256(), base_orders.size(), base_order_lines.size()};
        }
        // lineitem.tbl: same merge on (l_orderkey, l_linenumber), streaming over the base file.
        {
            InputFile base_lines(base + "/lineitem.tbl");
            Writer w(out + "/lineitem.tbl");
            auto ins = inserted_lines.begin();
            const char* p = base_lines.data();
            const char* end = p + base_lines.size();
            uint64_t base_rows = 0;
            while (p < end) {
                const char* nl = static_cast<const char*>(std::memchr(p, '\n', static_cast<size_t>(end - p)));
                std::string_view l(p, static_cast<size_t>(nl - p));
                p = nl + 1;
                ++base_rows;
                const int64_t key = leading_key(l);
                const std::pair<int64_t, int64_t> k{key, second_key(l)};
                while (ins != inserted_lines.end() && ins->first < k) w.line((ins++)->second);
                if (!deleted_base.count(key)) w.line(l);
            }
            while (ins != inserted_lines.end()) w.line((ins++)->second);
            const uint64_t rows = w.rows();
            OutputResult r = w.finish();
            outputs["lineitem.tbl"] = FileRecord{r.sha256, r.bytes, rows};
            inputs["base/lineitem.tbl"] = FileRecord{base_lines.sha256(), base_lines.size(), base_rows};
        }
        // The other six tables are unchanged by RF1 and RF2.
        for (const char* t : {"region", "nation", "supplier", "customer", "part", "partsupp"}) {
            const std::string file = std::string(t) + ".tbl";
            InputFile in(base + "/" + file);
            Writer w(out + "/" + file);
            w.bytes(in.data(), in.size());
            const uint64_t rows = count_lines(in);
            OutputResult r = w.finish();
            outputs[file] = FileRecord{r.sha256, r.bytes, rows};
            inputs["base/" + file] = FileRecord{in.sha256(), in.size(), rows};
            if (r.sha256 != inputs["base/" + file].sha256) throw std::runtime_error("copy of " + file + " differs");
        }
        const double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        rusage ru{};
        getrusage(RUSAGE_SELF, &ru);
        std::string m = "{\n";
        m += "  \"database\": \"RF8\",\n";
        m += "  \"kind\": \"SF10 base after the official refresh pairs RF1 then RF2, sets 1.." + std::to_string(sets) + ", applied in order\",\n";
        m += "  \"tool\": \"rf8apply 1.0\",\n";
        m += "  \"binary_sha256\": " + json_string(sha256_file_hex("/proc/self/exe")) + ",\n";
        m += "  \"file_order\": \"orders by o_orderkey and lineitem by (l_orderkey, l_linenumber), as dbgen writes them; inserted rows merged in key order\",\n";
        m += "  \"counts\": {\"rf1_orders\": " + std::to_string(rf1_orders) + ", \"rf1_lines\": " + std::to_string(rf1_lines) +
             ", \"rf2_orders\": " + std::to_string(rf2_orders) + ", \"rf2_deleted_base_orders\": " + std::to_string(rf2_base) +
             ", \"rf2_deleted_inserted_orders\": " + std::to_string(rf2_inserted) + "},\n";
        m += "  \"inputs\": " + record_json(inputs) + ",\n";
        m += "  \"outputs\": " + record_json(outputs) + ",\n";
        m += "  \"run\": {\"wall_seconds\": " + json_number(wall) + ", \"peak_rss_kb\": " + std::to_string(ru.ru_maxrss) + "}\n}\n";
        std::ofstream(out + "/manifest.json") << m;
        std::cerr << "rf8apply: done in " << wall << " s\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "rf8apply: error: " << e.what() << "\n";
        return 1;
    }
}
