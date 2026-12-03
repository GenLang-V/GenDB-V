#!/usr/bin/env python3
"""Test of `duckdb_baselines.for_duckdb` (README, Meaning: LIKE): the statement text DuckDB runs, and DuckDB's LIKE
with it against GenDB's meaning of LIKE.

GenDB's meaning is SQLSpec's `semantics/fns/like.rs` (PostgreSQL 18): without ESCAPE the escape is `\\`; the escape
followed by a character is that character; `%` is any sequence and `_` one character; a dangling escape raises 22025 only
when the matcher reaches it (`like_mt`, `like_any`, `like_scan`, `like_end`, ported below as the oracle). The test runs
every subject and pattern of up to 3 characters over a, b, %, _, \\ and a two-byte character through DuckDB in memory
with the statement text `for_duckdb` gives, and expects agreement on every pair whose pattern has no dangling escape
(those are refused by `for_duckdb` as bindings the reference cannot judge; DuckDB disagrees on a few of them).

Usage: python3 test_like_escape.py   (needs duckdb 1.5.6 and sqlglot, as the helper; about 5 s). Exit 0 when it passes.
"""
import itertools
import sys

sys.dont_write_bytecode = True
from duckdb_baselines import CannotJudge, dangling_escape, for_duckdb

ALPHABET = ["a", "b", "%", "_", "\\", "é"]


class Raise(Exception):
    """22025: the matcher reached a dangling escape."""


def tokens(pattern, escape="\\"):
    out, k = [], 0
    while k < len(pattern):
        c = pattern[k]
        if c == escape:
            if k + 1 >= len(pattern):
                out.append(("dangling",))
                break
            out.append(("lit", pattern[k + 1]))
            k += 2
            continue
        out.append(("any",) if c == "%" else ("one",) if c == "_" else ("lit", c))
        k += 1
    return out


def like_mt(t, p, i, j):
    if i < len(t) and j < len(p):
        kind = p[j][0]
        if kind == "dangling":
            raise Raise()
        if kind == "lit":
            return like_mt(t, p, i + 1, j + 1) if t[i] == p[j][1] else "nomatch"
        if kind == "one":
            return like_mt(t, p, i + 1, j + 1)
        return like_any(t, p, i, j + 1)
    if i < len(t):
        return "nomatch"
    return "match" if all(token[0] == "any" for token in p[j:]) else "abort"


def like_any(t, p, i, j):
    if j >= len(p):
        return "match"
    kind = p[j][0]
    if kind == "any":
        return like_any(t, p, i, j + 1)
    if kind == "one":
        return like_any(t, p, i + 1, j + 1) if i < len(t) else "abort"
    if kind == "dangling":
        raise Raise()
    while i < len(t):
        result = like_mt(t, p, i, j)
        if result != "nomatch":
            return result
        i += 1
    return "abort"


def gendb_like(subject, pattern):
    """GenDB's meaning of `subject LIKE pattern` (no ESCAPE clause): True, False or "error"."""
    try:
        return like_mt(list(subject), tokens(pattern), 0, 0) == "match"
    except Raise:
        return "error"


def literal(text):
    return "'" + text.replace("'", "''") + "'"


def test_statement_text():
    cases = [
        ("SELECT 1 FROM t WHERE s NOT LIKE '%special%requests%' AND k = 1", "SELECT 1 FROM t WHERE s NOT LIKE '%special%requests%' AND k = 1"),
        ("SELECT 1 FROM t WHERE s NOT LIKE '%a\\%b%' AND k = 1", "SELECT 1 FROM t WHERE s NOT LIKE '%a\\%b%' ESCAPE '\\' AND k = 1"),
        ("SELECT 1 FROM t WHERE s LIKE p AND k = 3", "SELECT 1 FROM t WHERE s LIKE p ESCAPE '\\' AND k = 3"),
        ("SELECT 1 FROM t WHERE s LIKE 'a\\%' ESCAPE '!' OR u LIKE 'x\\_y' GROUP BY 1", "SELECT 1 FROM t WHERE s LIKE 'a\\%' ESCAPE '!' OR u LIKE 'x\\_y' ESCAPE '\\' GROUP BY 1"),
        ("SELECT CASE WHEN s LIKE 'it''s\\%' THEN 1 ELSE 0 END FROM t", "SELECT CASE WHEN s LIKE 'it''s\\%' ESCAPE '\\' THEN 1 ELSE 0 END FROM t"),
        ("SELECT 'unlike' AS likely FROM t", "SELECT 'unlike' AS likely FROM t"),
    ]
    for given, expected in cases:
        got = for_duckdb(given)
        assert got == expected, f"for_duckdb({given!r}) = {got!r}, expected {expected!r}"
    for dangling in ("SELECT 1 FROM t WHERE s LIKE 'ab\\'", "SELECT 1 FROM t WHERE s LIKE 'x!' ESCAPE '!'"):
        try:
            for_duckdb(dangling)
        except CannotJudge:
            continue
        raise AssertionError(f"for_duckdb({dangling!r}) should refuse it")


def test_duckdb_agrees():
    import duckdb
    connection = duckdb.connect()
    words = ["".join(w) for n in range(4) for w in itertools.product(ALPHABET, repeat=n)]
    values = ", ".join(f"({k}, {literal(s)})" for k, s in enumerate(words))
    checked = 0
    for pattern in words:
        if dangling_escape(pattern, "\\"):
            continue
        sql = for_duckdb(f"SELECT k, s LIKE {literal(pattern)} FROM (VALUES {values}) AS v(k, s) ORDER BY k")
        got = [row[1] for row in connection.execute(sql).fetchall()]
        for subject, value in zip(words, got):
            want = gendb_like(subject, pattern)
            assert value == want, f"{subject!r} LIKE {pattern!r}: DuckDB {value}, GenDB {want} (statement {sql[:120]})"
            checked += 1
    return checked


if __name__ == "__main__":
    test_statement_text()
    pairs = test_duckdb_agrees()
    print(f"test_like_escape: passed (statement texts; DuckDB agrees with GenDB's meaning on {pairs} pairs)")
