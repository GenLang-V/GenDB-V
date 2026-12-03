// driftgen: makes one drifted TPC-H database from the eight dbgen base files.
//
//   driftgen --in DIR --out DIR --name NAME --seed N [--p2 P] [--p3 G] [--p4 Z] [--p5 ZF] [--p6 M]
//            [--master-seed N] [--threads T] [--dbgen-command STR] [--kit-version STR]
//   driftgen --stats-only --in DIR --out DIR --name NAME [...]   hashes and checks dbgen files, writes dbstats.json
//   driftgen --hash-test                                          prints H test values
//
// Output in --out: the eight <table>.tbl files (not in --stats-only mode), dbstats.json and manifest.json.
#include <sys/resource.h>
#include <unistd.h>

#include <chrono>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <thread>

#include "hash.h"
#include "json.h"
#include "read.h"
#include "stats.h"
#include "steps.h"
#include "write.h"

using namespace drift;

namespace {

constexpr const char* kGeneratorVersion = "driftgen 1.1";

struct Options {
    std::string in_dir, out_dir, name, dbgen_command, kit_version;
    uint64_t seed = 0, master_seed = 20261119;
    bool seed_given = false, stats_only = false, hash_test = false;
    int threads = 32;
    Knobs knobs;
};

[[noreturn]] void usage(const std::string& why) {
    std::cerr << "driftgen: " << why << "\n"
              << "usage: driftgen --in DIR --out DIR --name NAME --seed N [--p2 P] [--p3 G] [--p4 Z] [--p5 ZF] [--p6 M]\n"
              << "                [--master-seed N] [--threads T] [--dbgen-command STR] [--kit-version STR]\n"
              << "       driftgen --stats-only --in DIR --out DIR --name NAME [--threads T] [--dbgen-command STR] [--kit-version STR]\n"
              << "       driftgen --hash-test\n";
    std::exit(2);
}

Options parse_args(int argc, char** argv) {
    Options o;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto value = [&]() -> std::string {
            if (i + 1 >= argc) usage("missing value for " + a);
            return argv[++i];
        };
        if (a == "--in") o.in_dir = value();
        else if (a == "--out") o.out_dir = value();
        else if (a == "--name") o.name = value();
        else if (a == "--seed") { o.seed = std::stoull(value()); o.seed_given = true; }
        else if (a == "--master-seed") o.master_seed = std::stoull(value());
        else if (a == "--threads") o.threads = std::stoi(value());
        else if (a == "--dbgen-command") o.dbgen_command = value();
        else if (a == "--kit-version") o.kit_version = value();
        else if (a == "--p2") o.knobs.p2_displaced = std::stod(value());
        else if (a == "--p3") o.knobs.p3_gap = static_cast<uint32_t>(std::stoul(value()));
        else if (a == "--p4") o.knobs.p4_zipf = std::stod(value());
        else if (a == "--p5") o.knobs.p5_zipf = std::stod(value());
        else if (a == "--p6") o.knobs.p6_mult = static_cast<uint32_t>(std::stoul(value()));
        else if (a == "--stats-only") o.stats_only = true;
        else if (a == "--hash-test") o.hash_test = true;
        else usage("unknown argument " + a);
    }
    if (o.hash_test) return o;
    if (o.in_dir.empty() || o.out_dir.empty() || o.name.empty()) usage("--in, --out and --name are required");
    if (!o.stats_only && !o.seed_given) usage("--seed is required");
    const Knobs& k = o.knobs;
    if (k.p2_displaced < 0 || k.p2_displaced > 1) usage("--p2 must be in [0, 1]");
    if (k.p3_gap < 1) usage("--p3 must be >= 1");
    if (k.p4_zipf < 0 || k.p5_zipf < 0) usage("--p4 and --p5 must be >= 0");
    if (k.p6_mult < 1 || k.p6_mult > 8) usage("--p6 must be in 1..8 (one digit for E(v, j))");
    if (o.threads < 1) usage("--threads must be >= 1");
    return o;
}

// Prints H test vectors so that another implementation of the hash (the bindings program) can be checked.
void hash_test() {
    for (uint64_t seed : {0ULL, 20261119ULL, 0xFFFFFFFFFFFFFFFFULL}) {
        Hasher h(seed);
        for (uint32_t id : {0u, 13u, tag_id(kOrder, kLineitem, 0), tag_id(kBind)}) {
            std::printf("%llu %u 1 %llu\n", static_cast<unsigned long long>(seed), id, static_cast<unsigned long long>(h.h(id, 1)));
            std::printf("%llu %u 12345678901,7 %llu\n", static_cast<unsigned long long>(seed), id,
                        static_cast<unsigned long long>(h.h(id, 12345678901ULL, 7)));
            std::printf("%llu %u 3,2,1,4 %llu\n", static_cast<unsigned long long>(seed), id,
                        static_cast<unsigned long long>(h.h(id, {3, 2, 1, 4})));
        }
    }
}

class Clock {
public:
    double lap() {
        auto now = std::chrono::steady_clock::now();
        double s = std::chrono::duration<double>(now - last_).count();
        last_ = now;
        return s;
    }

private:
    std::chrono::steady_clock::time_point last_ = std::chrono::steady_clock::now();
};

std::string tag_table() {
    struct Entry { const char* name; uint32_t id; };
    const Entry entries[] = {
        {"order(table) P2 displaced", tag_id(kOrder)},
        {"order2(table) P2 tail sort", tag_id(kOrder2)},
        {"gap(part)", tag_id(kGap, kPart, 1)},
        {"gap(supplier)", tag_id(kGap, kSupplier, 1)},
        {"gap(customer)", tag_id(kGap, kCustomer, 1)},
        {"gap(orders)", tag_id(kGap, kOrders, 1)},
        {"skew(column)", tag_id(kSkew)},
        {"rank(column)", tag_id(kRank)},
        {"dom(column)", tag_id(kDom)},
        {"fan(orders.o_custkey)", tag_id(kFan, kOrders, 2)},
        {"fan(lineitem.l_orderkey)", tag_id(kFan, kLineitem, 1)},
        {"fan(lineitem.l_partkey)", tag_id(kFan, kLineitem, 2)},
        {"fan(lineitem.l_suppkey)", tag_id(kFan, kLineitem, 3)},
        {"fanrank(customer)", tag_id(kFanRank, kCustomer, 1)},
        {"fanrank(orders)", tag_id(kFanRank, kOrders, 1)},
        {"fanrank(part)", tag_id(kFanRank, kPart, 1)},
        {"fanrank4(partsupp.ps_suppkey)", tag_id(kFanRank4, kPartsupp, 2)},
        {"rflag(lineitem.l_returnflag)", tag_id(kRflag, kLineitem, 9)},
        {"mix", tag_id(kMix)},
        {"mixdata", tag_id(kMixData)},
        {"bind", tag_id(kBind)},
    };
    std::string s = "{\n    \"rule\": \"id = purpose * 10000 + table * 100 + column; tables: part 1, supplier 2, partsupp 3, customer 4, "
                    "orders 5, lineitem 6, nation 7, region 8; column = 1-based TPC-H position (0 = the row's primary key); "
                    "H(tag, k1..kn) = mix64(...mix64(mix64(seed + id * 0x9E3779B97F4A7C15) + k1)... + kn); u = (H >> 11) * 2^-53\",\n";
    for (size_t i = 0; i < sizeof entries / sizeof entries[0]; ++i)
        s += "    " + json_string(entries[i].name) + ": " + std::to_string(entries[i].id) + (i + 1 < sizeof entries / sizeof entries[0] ? ",\n" : "\n");
    return s + "  }";
}

long peak_rss_kb() {
    rusage ru{};
    getrusage(RUSAGE_SELF, &ru);
    return ru.ru_maxrss;
}

void write_text(const std::string& path, const std::string& text) {
    std::ofstream f(path);
    f << text;
    if (!f) throw std::runtime_error("cannot write " + path);
}

}  // namespace

int main(int argc, char** argv) {
    try {
        const Options opt = parse_args(argc, argv);
        if (opt.hash_test) {
            hash_test();
            return 0;
        }
        Clock clock;
        std::map<std::string, double> timing;
        const auto wall_start = std::chrono::steady_clock::now();

        Database db(opt.knobs.p6_mult);
        auto inputs = read_database(opt.in_dir, opt.threads, db);
        timing["read_and_check"] = clock.lap();

        const Hasher hash(opt.seed);
        const StepContext ctx{opt.knobs, hash, opt.threads};
        const KeyMap keys(opt.knobs.p3_gap, hash);
        if (!opt.stats_only) step1_domain_size(db, ctx);  // adds nation and region rows when m > 1
        init_output_order(db);
        if (!opt.stats_only) {
            step2_value_skew(db, ctx);
            step3_fanout(db, ctx);
            step4_derived(db, ctx);
        }
        timing["steps_1_to_4"] = clock.lap();
        write_text(opt.out_dir + "/dbstats.json", binding_stats_json(db, opt.threads));
        timing["binding_stats"] = clock.lap();

        std::vector<TableOutput> outputs;
        if (!opt.stats_only) {
            step6_row_order(db, ctx, keys);
            timing["step_6_row_order"] = clock.lap();
            outputs = write_database(db, inputs, opt.out_dir, hash, keys, opt.threads);
            timing["write"] = clock.lap();
        }
        // Input hashes were computed while the files were read.
        std::string inputs_json = "{\n";
        for (size_t t = 0; t < inputs.size(); ++t) {
            const std::string file = std::string(kTableNames[t]) + ".tbl";
            const size_t rows = t == kInRegion ? 5 : t == kInNation ? 25 : t == kInSupplier ? db.supplier.size()
                              : t == kInCustomer ? db.customer.size() : t == kInPart ? db.part.size()
                              : t == kInPartsupp ? db.partsupp.size() : t == kInOrders ? db.orders.size() : db.lineitem.size();
            inputs_json += "    " + json_string(file) + ": {\"sha256\": " + json_string(inputs[t]->sha256()) + ", \"bytes\": " +
                           std::to_string(inputs[t]->size()) + ", \"rows\": " + std::to_string(rows) + "}" + (t + 1 < inputs.size() ? ",\n" : "\n");
        }
        inputs_json += "  }";
        timing["wait_input_hashes"] = clock.lap();
        std::string outputs_json = "{\n";
        for (size_t t = 0; t < outputs.size(); ++t)
            outputs_json += "    " + json_string(outputs[t].file) + ": {\"sha256\": " + json_string(outputs[t].result.sha256) + ", \"bytes\": " +
                            std::to_string(outputs[t].result.bytes) + ", \"rows\": " + std::to_string(outputs[t].rows) + "}" +
                            (t + 1 < outputs.size() ? ",\n" : "\n");
        outputs_json += "  }";
        const double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - wall_start).count();

        char host[256] = {0};
        gethostname(host, sizeof host - 1);
        std::string timing_json = "{";
        for (auto it = timing.begin(); it != timing.end(); ++it)
            timing_json += (it == timing.begin() ? "" : ", ") + json_string(it->first) + ": " + json_number(it->second);
        timing_json += ", \"total\": " + json_number(wall) + "}";

        const Knobs& k = opt.knobs;
        std::string m = "{\n";
        m += "  \"database\": " + json_string(opt.name) + ",\n";
        m += "  \"kind\": " + json_string(opt.stats_only ? "dbgen files, read and checked by driftgen --stats-only" : "driftgen output") + ",\n";
        m += "  \"generator\": {\"version\": " + json_string(kGeneratorVersion) + ", \"binary_sha256\": " +
             json_string(sha256_file_hex("/proc/self/exe")) + "},\n";
        m += "  \"kit_version\": " + json_string(opt.kit_version) + ",\n";
        m += "  \"dbgen_command\": " + json_string(opt.dbgen_command) + ",\n";
        m += "  \"scale_factor\": " + std::to_string(db.scale) + ",\n";
        m += "  \"master_seed\": " + std::to_string(opt.master_seed) + ",\n";
        if (!opt.stats_only) {
            m += "  \"data_seed\": " + std::to_string(opt.seed) + ",\n";
            m += "  \"knobs\": {\"P2_displaced_share\": " + json_number(k.p2_displaced) + ", \"P3_gap_factor\": " + std::to_string(k.p3_gap) +
                 ", \"P4_zipf\": " + json_number(k.p4_zipf) + ", \"P5_zipf\": " + json_number(k.p5_zipf) +
                 ", \"P6_multiplier\": " + std::to_string(k.p6_mult) + "},\n";
            m += "  \"limits\": {\"max_lines_per_order_under_P5\": 64000, \"rule\": \"exact rule in databases.md\"},\n";
            m += "  \"step_order\": [\"1 domain size (P6)\", \"2 value skew (P4)\", \"3 fan-out (P5)\", \"4 derived columns\", "
                 "\"5 key mapping (P3)\", \"6 row order (P2)\"],\n";
            m += "  \"tag_ids\": " + tag_table() + ",\n";
        }
        m += "  \"input_rule_checks\": \"passed on every row: dense keys in order, p_retailprice formula, ps_suppkey formula, "
             "(l_partkey, l_suppkey) in partsupp formula, l_extendedprice = quantity * retail price, line-date offsets in dbgen's ranges, "
             "l_returnflag and l_linestatus rules, lines numbered 1..k per order, o_totalprice (integer cents, truncated twice), "
             "o_orderstatus rule, o_custkey mod 3 != 0\",\n";
        m += "  \"inputs\": " + inputs_json + ",\n";
        if (!opt.stats_only) m += "  \"outputs\": " + outputs_json + ",\n";
        m += "  \"binding_stats_file\": \"dbstats.json\",\n";
        m += "  \"check\": null,\n";
        m += "  \"run\": {\"threads\": " + std::to_string(opt.threads) + ", \"host\": " + json_string(host) + ", \"wall_seconds\": " +
             timing_json + ", \"peak_rss_kb\": " + std::to_string(peak_rss_kb()) + "}\n";
        m += "}\n";
        write_text(opt.out_dir + "/manifest.json", m);
        std::cerr << "driftgen: " << opt.name << " done in " << wall << " s, peak RSS " << peak_rss_kb() / 1024 << " MiB\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "driftgen: error: " << e.what() << "\n";
        return 1;
    }
}
