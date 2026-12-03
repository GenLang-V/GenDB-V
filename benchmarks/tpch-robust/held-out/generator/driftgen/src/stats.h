// Facts of the final database that the bindings program needs:
// value frequencies of the category columns that template parameters filter on, the nation and region lists,
// date spans, the largest l_quantity, and the median and largest per-order sum of l_quantity (Q18).
// Computed from the in-memory database after the drift steps, so no extra pass over the files.
#pragma once
#include <string>

#include "tables.h"

namespace drift {

std::string binding_stats_json(const Database& db, int threads);

}  // namespace drift
