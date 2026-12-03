"""Shared pieces of the Q13 case generators: a TPC-H-like comment vocabulary and the small tables."""
import os

WORDS = [
    "furiously", "sly", "careful", "blithe", "quick", "fluffy", "slow", "quiet", "ruthless", "thin", "close",
    "dogged", "daring", "brave", "stealthy", "permanent", "enticing", "idle", "busy", "regular", "final",
    "ironic", "even", "bold", "silent", "special", "pending", "unusual", "express", "packages", "requests",
    "accounts", "deposits", "foxes", "ideas", "theodolites", "pinto", "beans", "instructions", "dependencies",
    "excuses", "platelets", "asymptotes", "courts", "dolphins", "multipliers", "sauternes", "warthogs",
    "frets", "dinos", "attainments", "somas", "Tiresias", "patterns", "forges", "braids", "hockey", "players",
    "frays", "warhorses", "dugouts", "notornis", "epitaphs", "pearls", "tithes", "waters", "orbits", "gifts",
    "sheaves", "depths", "sentiments", "decoys", "realms", "pains", "grouches", "escapades", "sleep", "wake",
    "are", "were", "is", "haggle", "nag", "use", "boost", "affix", "detect", "integrate", "maintain", "nod",
    "was", "lose", "sublate", "solve", "thrash", "promise", "engage", "hinder", "print", "x-ray", "breach",
    "eat", "grow", "impress", "mold", "poach", "serve", "run", "dazzle", "snooze", "doze", "unwind", "kindle",
    "play", "hang", "believe", "doubt", "cajole", "about", "above", "according", "to", "across", "after",
    "against", "along", "alongside", "of", "among", "around", "at", "atop", "before", "behind", "beneath",
    "beside", "besides", "between", "beyond", "by", "despite", "during", "except", "for", "from", "inside",
    "instead", "into", "near", "on", "outside", "over", "past", "since", "through", "throughout", "toward",
    "under", "until", "up", "upon", "without", "with", "within", "quickly", "carefully", "blithely",
    "slyly", "fluffily", "furiously", "boldly", "evenly", "finally", "ironically", "regularly", "silently",
]


def words_sql(extra=None):
    ws = list(WORDS) + list(extra or [])
    return "[" + ", ".join("'" + w.replace("'", "''") + "'" for w in ws) + "]", len(ws)


def comment_sql(row, seed, nwords_lo, nwords_hi, words, nw, salt=0):
    """A comment of nwords_lo..nwords_hi words chosen by hashes of (row, seed): an SQL expression."""
    parts = []
    span = nwords_hi - nwords_lo + 1
    for j in range(nwords_hi):
        w = f"{words}[1 + (hash({row}, {seed}, {salt + 100 + j}) % {nw})::BIGINT]"
        if j < nwords_lo:
            parts.append(w)
        else:
            parts.append(f"CASE WHEN hash({row}, {seed}, {salt + 99}) % {span} >= {j - nwords_lo + 1} THEN {w} ELSE NULL END")
    return "concat_ws(' ', " + ", ".join(parts) + ")"


def small_tables(run, con, gc):
    nations = ["ALGERIA", "ARGENTINA", "BRAZIL", "CANADA", "EGYPT", "ETHIOPIA", "FRANCE", "GERMANY", "INDIA",
               "INDONESIA", "IRAN", "IRAQ", "JAPAN", "JORDAN", "KENYA", "MOROCCO", "MOZAMBIQUE", "PERU", "CHINA",
               "ROMANIA", "SAUDI ARABIA", "VIETNAM", "RUSSIA", "UNITED KINGDOM", "UNITED STATES"]
    vals = ", ".join(f"({i}, '{n}', {i % 5}, 'nation {i}')" for i, n in enumerate(nations))
    gc.write_table(run, "nation", f"SELECT * FROM (VALUES {vals}) t(n_nationkey, n_name, n_regionkey, n_comment)", con)
    regs = ["AFRICA", "AMERICA", "ASIA", "EUROPE", "MIDDLE EAST"]
    vals = ", ".join(f"({i}, '{n}', 'region {i}')" for i, n in enumerate(regs))
    gc.write_table(run, "region", f"SELECT * FROM (VALUES {vals}) t(r_regionkey, r_name, r_comment)", con)
    con.execute("CREATE TABLE e_part AS SELECT 1::BIGINT p_partkey, ''::VARCHAR p_name, ''::VARCHAR p_mfgr, ''::VARCHAR p_brand, "
                "''::VARCHAR p_type, 1::BIGINT p_size, ''::VARCHAR p_container, 1.00::DECIMAL(15,2) p_retailprice, ''::VARCHAR p_comment LIMIT 0")
    gc.write_table(run, "part", "SELECT * FROM e_part", con)
    con.execute("CREATE TABLE e_supp AS SELECT 1::BIGINT s_suppkey, ''::VARCHAR s_name, ''::VARCHAR s_address, 1::BIGINT s_nationkey, "
                "''::VARCHAR s_phone, 1.00::DECIMAL(15,2) s_acctbal, ''::VARCHAR s_comment LIMIT 0")
    gc.write_table(run, "supplier", "SELECT * FROM e_supp", con)
    con.execute("CREATE TABLE e_ps AS SELECT 1::BIGINT ps_partkey, 1::BIGINT ps_suppkey, 1::BIGINT ps_availqty, "
                "1.00::DECIMAL(15,2) ps_supplycost, ''::VARCHAR ps_comment LIMIT 0")
    gc.write_table(run, "partsupp", "SELECT * FROM e_ps", con)
    con.execute("CREATE TABLE e_li AS SELECT 1::BIGINT l_orderkey, 1::BIGINT l_partkey, 1::BIGINT l_suppkey, 1::BIGINT l_linenumber, "
                "1.00::DECIMAL(15,2) l_quantity, 1.00::DECIMAL(15,2) l_extendedprice, 1.00::DECIMAL(15,2) l_discount, "
                "1.00::DECIMAL(15,2) l_tax, ''::VARCHAR l_returnflag, ''::VARCHAR l_linestatus, DATE '1995-01-01' l_shipdate, "
                "DATE '1995-01-01' l_commitdate, DATE '1995-01-01' l_receiptdate, ''::VARCHAR l_shipinstruct, ''::VARCHAR l_shipmode, "
                "''::VARCHAR l_comment LIMIT 0")
    gc.write_table(run, "lineitem", "SELECT * FROM e_li", con)


def env():
    seed = int(os.environ["GENDB_CASE_SEED"])
    size = int(os.environ["GENDB_CASE_DATA_BYTES"])
    threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))
    return seed, size, threads


# text bytes of one orders row besides the comment (keys, status, price, date, priority, clerk, flag, separators)
ORDERS_FIXED = 70
CUSTOMER_ROW = 60
