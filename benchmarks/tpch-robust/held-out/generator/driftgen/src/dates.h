// Calendar dates as day numbers (days since 1970-01-01, proleptic Gregorian calendar).
// dbgen's own calendar treats 2000 as a common year, but dbgen never writes a date after 1998;
// shifted dates (P6) use the real Gregorian calendar, as every database date type does.
#pragma once
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <string>

namespace drift {

// Howard Hinnant's days_from_civil / civil_from_days.
inline int32_t days_from_civil(int y, unsigned m, unsigned d) {
    y -= m <= 2;
    const int era = (y >= 0 ? y : y - 399) / 400;
    const unsigned yoe = static_cast<unsigned>(y - era * 400);
    const unsigned doy = (153 * (m + (m > 2 ? -3 : 9)) + 2) / 5 + d - 1;
    const unsigned doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    return era * 146097 + static_cast<int>(doe) - 719468;
}

inline void civil_from_days(int32_t z, int& y, unsigned& m, unsigned& d) {
    z += 719468;
    const int era = (z >= 0 ? z : z - 146096) / 146097;
    const unsigned doe = static_cast<unsigned>(z - era * 146097);
    const unsigned yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    y = static_cast<int>(yoe) + era * 400;
    const unsigned doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    const unsigned mp = (5 * doy + 2) / 153;
    d = doy - (153 * mp + 2) / 5 + 1;
    m = mp < 10 ? mp + 3 : mp - 9;
    y += (m <= 2);
}

// Parses "YYYY-MM-DD" (exactly 10 bytes).
inline int32_t parse_date(const char* s) {
    auto dig = [&](int i) {
        unsigned c = static_cast<unsigned char>(s[i]) - '0';
        if (c > 9) throw std::runtime_error("bad date: " + std::string(s, 10));
        return static_cast<int>(c);
    };
    if (s[4] != '-' || s[7] != '-') throw std::runtime_error("bad date: " + std::string(s, 10));
    int y = dig(0) * 1000 + dig(1) * 100 + dig(2) * 10 + dig(3);
    int m = dig(5) * 10 + dig(6);
    int d = dig(8) * 10 + dig(9);
    return days_from_civil(y, static_cast<unsigned>(m), static_cast<unsigned>(d));
}

// Writes "YYYY-MM-DD" (10 bytes) to out; years 1000..9999.
inline char* format_date(int32_t day, char* out) {
    int y; unsigned m, d;
    civil_from_days(day, y, m, d);
    out[0] = static_cast<char>('0' + y / 1000);
    out[1] = static_cast<char>('0' + y / 100 % 10);
    out[2] = static_cast<char>('0' + y / 10 % 10);
    out[3] = static_cast<char>('0' + y % 10);
    out[4] = '-';
    out[5] = static_cast<char>('0' + m / 10);
    out[6] = static_cast<char>('0' + m % 10);
    out[7] = '-';
    out[8] = static_cast<char>('0' + d / 10);
    out[9] = static_cast<char>('0' + d % 10);
    return out + 10;
}

inline std::string date_string(int32_t day) {
    char buf[10];
    format_date(day, buf);
    return std::string(buf, 10);
}

// dbgen constants (dss.h): STARTDATE 1992-01-01, CURRENTDATE 1995-06-17, TOTDATE 2557 days (7 years).
// o_orderdate is drawn from STARTDATE .. ENDDATE - 151 days = 1998-08-02: 2406 days.
inline const int32_t kStartDay = days_from_civil(1992, 1, 1);
inline const int32_t kCurrentDay = days_from_civil(1995, 6, 17);
constexpr int32_t kTotDays = 2557;
constexpr int32_t kOrderDays = 2406;

}  // namespace drift
