#pragma once
#include <memory>
#include <string>
#include <vector>

#include "io.h"
#include "tables.h"

namespace drift {

// File order used everywhere: region, nation, supplier, customer, part, partsupp, orders, lineitem.
enum InputIndex { kInRegion = 0, kInNation, kInSupplier, kInCustomer, kInPart, kInPartsupp, kInOrders, kInLineitem };
extern const char* const kTableNames[8];

// Parses <dir>/<table>.tbl for all eight tables into db and checks dbgen's rules on every row.
// The returned files stay mapped: rows refer to their input lines. Each file's SHA-256 is computed while it is read.
std::vector<std::unique_ptr<InputFile>> read_database(const std::string& dir, int threads, Database& db);

}  // namespace drift
