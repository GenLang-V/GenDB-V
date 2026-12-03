// Zipf draw: a cumulative table in 64-bit floats, built in rank order, searched with binary search.
// P(rank r) is proportional to r^(-z), r = 1..n.
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <vector>

namespace drift {

class ZipfTable {
public:
    ZipfTable() = default;
    ZipfTable(uint64_t n, double z) : cumulative_(n) {
        double sum = 0.0;
        for (uint64_t r = 1; r <= n; ++r) {
            sum += std::pow(static_cast<double>(r), -z);
            cumulative_[r - 1] = sum;
        }
    }
    uint64_t size() const { return cumulative_.size(); }

    // Returns the 0-based rank r - 1: the smallest r with cumulative[r] > u * total (inverse CDF).
    uint64_t rank(double u) const {
        const double target = u * cumulative_.back();
        auto it = std::upper_bound(cumulative_.begin(), cumulative_.end(), target);
        if (it == cumulative_.end()) --it;  // u * total rounds up to the total: last rank
        return static_cast<uint64_t>(it - cumulative_.begin());
    }

private:
    std::vector<double> cumulative_;
};

}  // namespace drift
