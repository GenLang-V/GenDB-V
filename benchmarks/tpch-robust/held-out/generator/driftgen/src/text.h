// Parsing and formatting of dbgen .tbl fields: pipe-separated, a trailing '|' after the last column,
// integers in plain decimal, money and fractions as dollars.cents with two digits (print.c dbg_print).
#pragma once
#include <charconv>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>

namespace drift {

struct Fields {
    static constexpr int kMax = 17;
    std::string_view f[kMax];
    int count = 0;
    std::string_view operator[](int i) const { return f[i]; }
};

// Splits one .tbl line into its columns; the line must end with '|' and hold exactly `expected` columns.
inline Fields split_fields(const char* line, size_t len, int expected) {
    Fields out;
    size_t start = 0;
    for (size_t i = 0; i < len; ++i) {
        if (line[i] == '|') {
            if (out.count >= Fields::kMax) throw std::runtime_error("too many columns: " + std::string(line, len));
            out.f[out.count++] = std::string_view(line + start, i - start);
            start = i + 1;
        }
    }
    if (start != len || out.count != expected) throw std::runtime_error("malformed .tbl line: " + std::string(line, len));
    return out;
}

inline int64_t parse_int(std::string_view s) {
    int64_t v = 0;
    auto r = std::from_chars(s.data(), s.data() + s.size(), v);
    if (r.ec != std::errc() || r.ptr != s.data() + s.size()) throw std::runtime_error("bad integer: " + std::string(s));
    return v;
}

// "-123.45" -> -12345 cents. dbgen always writes two decimals.
inline int64_t parse_money(std::string_view s) {
    bool neg = !s.empty() && s[0] == '-';
    if (neg) s.remove_prefix(1);
    size_t dot = s.find('.');
    if (dot == std::string_view::npos || s.size() - dot != 3) throw std::runtime_error("bad money: " + std::string(s));
    int64_t v = parse_int(s.substr(0, dot)) * 100 + parse_int(s.substr(dot + 1));
    return neg ? -v : v;
}

inline void append_int(std::string& out, int64_t v) {
    char buf[24];
    auto r = std::to_chars(buf, buf + sizeof buf, v);
    out.append(buf, static_cast<size_t>(r.ptr - buf));
}

// dbgen DT_MONEY: optional '-', dollars, '.', two-digit cents. (dbgen casts to int; values here can exceed 2^31
// cents only where P5 makes very large orders, and are then written exactly.)
inline void append_money(std::string& out, int64_t cents) {
    if (cents < 0) {
        out.push_back('-');
        cents = -cents;
    }
    append_int(out, cents / 100);
    out.push_back('.');
    const int64_t c = cents % 100;
    out.push_back(static_cast<char>('0' + c / 10));
    out.push_back(static_cast<char>('0' + c % 10));
}

inline void append_field(std::string& out, std::string_view v) {
    out.append(v.data(), v.size());
    out.push_back('|');
}

}  // namespace drift
