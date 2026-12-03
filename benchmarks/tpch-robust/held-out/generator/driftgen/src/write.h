#pragma once
#include <memory>
#include <string>
#include <vector>

#include "hash.h"
#include "io.h"
#include "steps.h"
#include "tables.h"

namespace drift {

struct TableOutput {
    std::string file;  // e.g. "lineitem.tbl"
    uint64_t rows = 0;
    OutputResult result;
};

// Writes the eight tables to out_dir in dbgen's .tbl format, in each table's output order.
// Keys pass through `keys` (P3); flags get their P6 letters; untouched columns are copied from the input line.
std::vector<TableOutput> write_database(const Database& db, const std::vector<std::unique_ptr<InputFile>>& inputs,
                                        const std::string& out_dir, const Hasher& hash, const KeyMap& keys, int threads);

}  // namespace drift
