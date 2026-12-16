"""4-Way Semantic-Fidelity Verifier & Canonical SHA-256 Certificate Auditor.

Closes the SCI=infinity Semantic Fidelity Gap (arXiv:2610.08144) by verifying
100% bit-for-bit parity across four independent execution oracles on every
golden vector emitted by Lean 4.37.0 (EmitGoldenVectors.lean):
  1. Pure-Init Lean 4.37.0 compiled kernel executable oracle (golden_vectors.json)
  2. Compiled Zero-Dep C++20/AVX-512F DLL (artifacts/build/sqlcert_core.dll)
  3. Pure-Python reference mirror (sqlcert.uexpr)
  4. Live in-memory sqlite3 SQL engine execution
"""

from __future__ import annotations

import hashlib
import json
import sqlite3
from dataclasses import asdict, dataclass, field, is_dataclass
from pathlib import Path
from typing import Any

from sqlcert.fanout_guard import canonical_cert_digest
from sqlcert.native_bridge import (
    REPO_ROOT,
    native_eval_avg_decomp,
    native_eval_bag_distinct,
    native_eval_count_star_vs_col,
    native_eval_join_fanout,
    native_eval_left_pushdown,
    native_eval_not_in,
    native_eval_order_limit,
    native_eval_two_hop_fanout,
    native_eval_val3_eq,
    native_eval_val3_logic,
    native_has_avx512f,
    native_sha256_hex,
)
from sqlcert.uexpr import (
    Val3,
    eq_opt,
    eval_avg_decomp,
    eval_bag_distinct,
    eval_count_star_vs_col,
    eval_join_fanout,
    eval_left_pushdown,
    eval_not_in_vs_not_exists,
    eval_order_limit,
    eval_two_hop_fanout,
    ind3,
    k_and,
    k_not,
    k_or,
)

DEFAULT_GOLDEN_VECTORS_PATH = REPO_ROOT / "artifacts" / "golden_vectors.json"
DEFAULT_GOLDEN_SHA256_PATH = REPO_ROOT / "artifacts" / "golden_vectors.sha256"


@dataclass(frozen=True)
class VectorParityRecord:
    vector_id: str
    category: str
    matched: bool
    lean_expected: dict[str, Any]
    cpp_actual: dict[str, Any]
    python_actual: dict[str, Any]
    sqlite_actual: dict[str, Any]
    mismatches: tuple[str, ...] = field(default_factory=tuple)


@dataclass(frozen=True)
class FourWayParityReport:
    all_passed: bool
    digest_verified: bool
    expected_sha256: str
    actual_sha256: str
    native_avx512f: bool
    total_vectors: int
    passed_vectors: int
    failed_vectors: int
    records: tuple[VectorParityRecord, ...] = field(default_factory=tuple)
    error: str = ""


def verify_golden_vectors_digest(
    vectors_path: Path = DEFAULT_GOLDEN_VECTORS_PATH,
    sha_path: Path = DEFAULT_GOLDEN_SHA256_PATH,
) -> tuple[bool, str, str]:
    """Fail-closed SHA-256 check over golden_vectors.json using BOTH Python & C++20 DLL."""
    if not vectors_path.exists() or not sha_path.exists():
        return False, "", ""
    raw = vectors_path.read_bytes()
    py_hex = hashlib.sha256(raw).hexdigest().lower()
    cpp_hex = native_sha256_hex(raw).lower()
    expected_line = sha_path.read_text(encoding="utf-8").strip()
    expected_hex = expected_line.split()[0].lower() if expected_line else ""
    ok = (
        len(expected_hex) == 64
        and py_hex == expected_hex
        and cpp_hex == expected_hex
    )
    return ok, expected_hex, py_hex


def verify_certificate_digest(cert: Any) -> tuple[bool, str]:
    """Fail-closed canonical SHA-256 verification of EquivCert / RewriteCert / FanoutCert (ATK-09)."""
    if is_dataclass(cert) and not isinstance(cert, type):
        data = asdict(cert)
    elif isinstance(cert, dict):
        data = dict(cert)
    else:
        return False, "Unsupported certificate object type (fail-closed)."

    claimed = data.pop("sha256", None)
    if not isinstance(claimed, str) or len(claimed) != 64:
        return False, "Missing or malformed 64-char SHA-256 digest (fail-closed)."

    # Canonical recomputation cross-checked across Python hashlib + C++20 DLL
    canonical_bytes = json.dumps(
        data, sort_keys=True, separators=(",", ":"), ensure_ascii=True
    ).encode("utf-8")
    py_hex = hashlib.sha256(canonical_bytes).hexdigest().lower()
    cpp_hex = native_sha256_hex(canonical_bytes).lower()
    expected_via_helper = canonical_cert_digest(data).lower()

    if py_hex != cpp_hex or py_hex != expected_via_helper:
        return False, "Internal SHA-256 parity mismatch between Python and C++20 DLL (fail-closed)."
    if claimed.lower() != py_hex:
        return (
            False,
            f"TAMPERED CERTIFICATE (ATK-09): claimed sha256={claimed[:16]}... "
            f"!= recomputed={py_hex[:16]}...",
        )
    return True, "Certificate SHA-256 verified bit-for-bit across Python and C++20 DLL."


# ---------------------------------------------------------------------------
# Live sqlite3 SQL Oracle for Every Golden Vector Category
# ---------------------------------------------------------------------------


def _sql_lit(v: int | None) -> str:
    return "NULL" if v is None else str(int(v))


def _sql_tag_expr(tag: int) -> str:
    if tag == 0:
        return "(1 = 0)"
    if tag == 1:
        return "(1 = 1)"
    return "(NULL = 1)"


def _sql_eval_val3_expr(conn: sqlite3.Connection, sql_expr: str) -> tuple[int, int]:
    row = conn.execute(
        f"SELECT CASE WHEN ({sql_expr}) IS NULL THEN 2 "
        f"WHEN ({sql_expr}) THEN 1 ELSE 0 END"
    ).fetchone()
    tag = int(row[0])
    ind_row = conn.execute(
        f"SELECT COUNT(*) FROM (SELECT 1) WHERE ({sql_expr})"
    ).fetchone()
    return tag, int(ind_row[0])


def eval_vector_sqlite(vec: dict[str, Any]) -> dict[str, Any]:
    """Execute golden vector semantics on a live in-memory sqlite3 connection."""
    cat = vec["category"]
    conn = sqlite3.connect(":memory:")
    try:
        if cat == "val3_eq":
            a_s = _sql_lit(vec["a"])
            b_s = _sql_lit(vec["b"])
            eq_tag, eq_ind = _sql_eval_val3_expr(conn, f"{a_s} = {b_s}")
            not_tag, not_ind = _sql_eval_val3_expr(conn, f"NOT ({a_s} = {b_s})")
            return {
                "eq_tag": eq_tag,
                "ind3": eq_ind,
                "not_tag": not_tag,
                "not_ind3": not_ind,
            }

        if cat == "val3_logic":
            ta = _sql_tag_expr(int(vec["a_tag"]))
            tb = _sql_tag_expr(int(vec["b_tag"]))
            and_tag, and_ind = _sql_eval_val3_expr(conn, f"{ta} AND {tb}")
            or_tag, or_ind = _sql_eval_val3_expr(conn, f"{ta} OR {tb}")
            return {
                "and_tag": and_tag,
                "and_ind3": and_ind,
                "or_tag": or_tag,
                "or_ind3": or_ind,
            }

        if cat == "bag_distinct":
            conn.execute("CREATE TABLE bag (k INTEGER)")
            for idx, m in enumerate(vec["multiplicities"]):
                for _ in range(int(m)):
                    conn.execute("INSERT INTO bag (k) VALUES (?)", (idx,))
            raw_card = int(conn.execute("SELECT COUNT(*) FROM bag").fetchone()[0])
            dist_card = int(
                conn.execute("SELECT COUNT(*) FROM (SELECT DISTINCT k FROM bag)").fetchone()[0]
            )
            dbl_card = int(
                conn.execute(
                    "SELECT COUNT(*) FROM (SELECT DISTINCT k FROM (SELECT DISTINCT k FROM bag))"
                ).fetchone()[0]
            )
            return {
                "raw_card": raw_card,
                "distinct_card": dist_card,
                "double_distinct_card": dbl_card,
                "distinct_elim_exact": raw_card == dist_card,
            }

        if cat == "grain_fanout":
            conn.execute("CREATE TABLE facts (rid INTEGER, jk INTEGER, measure INTEGER)")
            conn.execute("CREATE TABLE dims (jk INTEGER, val INTEGER)")
            for f in vec["facts"]:
                for _ in range(int(f["mult"])):
                    conn.execute(
                        "INSERT INTO facts (rid, jk, measure) VALUES (?, ?, ?)",
                        (int(f["row_id"]), f["join_key"], int(f["measure"])),
                    )
            for d in vec["dims"]:
                for _ in range(int(d["mult"])):
                    conn.execute(
                        "INSERT INTO dims (jk, val) VALUES (?, ?)",
                        (d["join_key"], d["val"]),
                    )
            base_sum = int(
                conn.execute("SELECT COALESCE(SUM(measure), 0) FROM facts").fetchone()[0]
            )
            inner_sum = int(
                conn.execute(
                    "SELECT COALESCE(SUM(f.measure), 0) FROM facts f INNER JOIN dims d ON f.jk = d.jk"
                ).fetchone()[0]
            )
            left_sum = int(
                conn.execute(
                    "SELECT COALESCE(SUM(f.measure), 0) FROM facts f LEFT JOIN dims d ON f.jk = d.jk"
                ).fetchone()[0]
            )
            semi_sum = int(
                conn.execute(
                    "SELECT COALESCE(SUM(f.measure), 0) FROM facts f "
                    "WHERE EXISTS (SELECT 1 FROM dims d WHERE d.jk = f.jk)"
                ).fetchone()[0]
            )
            left_preagg_sum = int(
                conn.execute(
                    "SELECT COALESCE(SUM(f.measure), 0) FROM facts f "
                    "LEFT JOIN (SELECT jk FROM dims WHERE jk IS NOT NULL GROUP BY jk) d "
                    "ON f.jk = d.jk"
                ).fetchone()[0]
            )
            max_mu = int(
                conn.execute(
                    "SELECT COALESCE(MAX(mu), 0) FROM ("
                    "SELECT (SELECT COUNT(*) FROM dims d WHERE d.jk = f.jk) AS mu FROM facts f)"
                ).fetchone()[0]
            )
            return {
                "base_sum": base_sum,
                "inner_join_sum": inner_sum,
                "left_join_sum": left_sum,
                "semijoin_sum": semi_sum,
                "left_preagg_sum": left_preagg_sum,
                "max_join_mult": max_mu,
                "fanout_detected": max_mu >= 2,
            }

        if cat == "two_hop_fanout":
            conn.execute("CREATE TABLE facts (rid INTEGER, jk INTEGER, measure INTEGER)")
            conn.execute("CREATE TABLE dims1 (jk INTEGER, nk INTEGER)")
            conn.execute("CREATE TABLE dims2 (jk INTEGER)")
            for f in vec["facts"]:
                for _ in range(int(f["mult"])):
                    conn.execute(
                        "INSERT INTO facts VALUES (?, ?, ?)",
                        (int(f["row_id"]), f["join_key"], int(f["measure"])),
                    )
            for d1 in vec["dims1"]:
                for _ in range(int(d1["mult"])):
                    conn.execute("INSERT INTO dims1 VALUES (?, ?)", (d1["join_key"], d1["next_key"]))
            for d2 in vec["dims2"]:
                for _ in range(int(d2["mult"])):
                    conn.execute("INSERT INTO dims2 VALUES (?)", (d2["join_key"],))
            base_s = int(conn.execute("SELECT COALESCE(SUM(measure), 0) FROM facts").fetchone()[0])
            hop1_s = int(
                conn.execute(
                    "SELECT COALESCE(SUM(f.measure), 0) FROM facts f INNER JOIN dims1 d1 ON f.jk = d1.jk"
                ).fetchone()[0]
            )
            hop2_s = int(
                conn.execute(
                    "SELECT COALESCE(SUM(f.measure), 0) FROM facts f "
                    "INNER JOIN dims1 d1 ON f.jk = d1.jk "
                    "INNER JOIN dims2 d2 ON d1.nk = d2.jk"
                ).fetchone()[0]
            )
            return {
                "base_sum": base_s,
                "hop1_sum": hop1_s,
                "hop2_sum": hop2_s,
                "fanout_detected": hop2_s > base_s,
            }

        if cat == "left_join_pushdown":
            conn.execute("CREATE TABLE r (id INTEGER)")
            conn.execute("CREATE TABLE s (rid INTEGER, v INTEGER)")
            conn.execute("INSERT INTO r VALUES (1)")
            s_rid = 1 if vec["on_matched"] else 999
            for sv in vec["s_vals"]:
                conn.execute("INSERT INTO s VALUES (?, ?)", (s_rid, int(sv)))
            target = int(vec["target"])
            if int(vec["mode"]) == 0:
                where_cnt = int(
                    conn.execute(
                        f"SELECT COUNT(*) FROM r LEFT JOIN s ON r.id = s.rid WHERE s.v = {target}"
                    ).fetchone()[0]
                )
                on_cnt = int(
                    conn.execute(
                        f"SELECT COUNT(*) FROM r LEFT JOIN s ON r.id = s.rid AND s.v = {target}"
                    ).fetchone()[0]
                )
            else:
                where_cnt = int(
                    conn.execute(
                        f"SELECT COUNT(*) FROM r LEFT JOIN s ON r.id = s.rid "
                        f"WHERE (s.v IS NULL OR s.v = {target})"
                    ).fetchone()[0]
                )
                on_cnt = int(
                    conn.execute(
                        f"SELECT COUNT(*) FROM r LEFT JOIN s ON r.id = s.rid "
                        f"AND (s.v IS NULL OR s.v = {target})"
                    ).fetchone()[0]
                )
            return {
                "where_count": where_cnt,
                "on_push_count": on_cnt,
                "pushdown_exact": where_cnt == on_cnt,
            }

        if cat == "not_in_vs_not_exists":
            conn.execute("CREATE TABLE r (x INTEGER)")
            conn.execute("CREATE TABLE s (y INTEGER)")
            conn.execute("INSERT INTO r VALUES (?)", (vec["probe"],))
            for sv in vec["subquery_vals"]:
                conn.execute("INSERT INTO s VALUES (?)", (sv,))
            ni_tag = int(
                conn.execute(
                    "SELECT CASE WHEN (r.x NOT IN (SELECT s.y FROM s)) IS NULL THEN 2 "
                    "WHEN (r.x NOT IN (SELECT s.y FROM s)) THEN 1 ELSE 0 END FROM r"
                ).fetchone()[0]
            )
            ni_ind = int(
                conn.execute(
                    "SELECT COUNT(*) FROM r WHERE r.x NOT IN (SELECT s.y FROM s)"
                ).fetchone()[0]
            )
            ne_tag = int(
                conn.execute(
                    "SELECT CASE WHEN (NOT EXISTS (SELECT 1 FROM s WHERE s.y = r.x)) IS NULL THEN 2 "
                    "WHEN (NOT EXISTS (SELECT 1 FROM s WHERE s.y = r.x)) THEN 1 ELSE 0 END FROM r"
                ).fetchone()[0]
            )
            ne_ind = int(
                conn.execute(
                    "SELECT COUNT(*) FROM r WHERE NOT EXISTS (SELECT 1 FROM s WHERE s.y = r.x)"
                ).fetchone()[0]
            )
            return {
                "not_in_tag": ni_tag,
                "not_in_ind3": ni_ind,
                "not_exists_tag": ne_tag,
                "not_exists_ind3": ne_ind,
                "ind3_equal": ni_ind == ne_ind,
            }

        if cat == "count_star_vs_col":
            conn.execute("CREATE TABLE t (x INTEGER)")
            for v in vec["col_vals"]:
                conn.execute("INSERT INTO t VALUES (?)", (v,))
            row = conn.execute("SELECT COUNT(*), COUNT(x) FROM t").fetchone()
            cs, cc = int(row[0]), int(row[1])
            return {"count_star": cs, "count_col": cc, "counts_equal": cs == cc}

        if cat == "avg_decomp":
            s1, n1, s2, n2 = int(vec["s1"]), int(vec["n1"]), int(vec["s2"]), int(vec["n2"])
            conn.execute("CREATE TABLE t (g INTEGER, x INTEGER)")
            conn.execute("INSERT INTO t VALUES (1, ?)", (s1,))
            for _ in range(n1 - 1):
                conn.execute("INSERT INTO t VALUES (1, 0)")
            conn.execute("INSERT INTO t VALUES (2, ?)", (s2,))
            for _ in range(n2 - 1):
                conn.execute("INSERT INTO t VALUES (2, 0)")
            row = conn.execute(
                "SELECT 2 * n1 * n2 * (s1 + s2), (s1 * n2 + s2 * n1) * (n1 + n2) FROM ("
                "SELECT SUM(CASE WHEN g = 1 THEN x ELSE 0 END) AS s1, "
                "SUM(CASE WHEN g = 1 THEN 1 ELSE 0 END) AS n1, "
                "SUM(CASE WHEN g = 2 THEN x ELSE 0 END) AS s2, "
                "SUM(CASE WHEN g = 2 THEN 1 ELSE 0 END) AS n2 FROM t)"
            ).fetchone()
            true_cross, avg_of_avg_cross = int(row[0]), int(row[1])
            true_avg = float(conn.execute("SELECT AVG(x) FROM t").fetchone()[0])
            avg_of_avg = float(
                conn.execute(
                    "SELECT AVG(a) FROM (SELECT AVG(x) AS a FROM t GROUP BY g)"
                ).fetchone()[0]
            )
            fp_equal = abs(true_avg - avg_of_avg) < 1e-12
            exact_equal = true_cross == avg_of_avg_cross
            assert fp_equal == exact_equal, "SQLite float AVG drifted from exact rational identity"
            return {
                "true_cross": true_cross,
                "avg_of_avg_cross": avg_of_avg_cross,
                "avg_of_avg_exact": exact_equal,
            }

        if cat == "order_limit":
            conn.execute("CREATE TABLE t (k INTEGER, id INTEGER)")
            for k, rid in vec["rows"]:
                conn.execute("INSERT INTO t VALUES (?, ?)", (int(k), int(rid)))
            limit = int(vec["limit"])
            top_rows = [
                [int(r[0]), int(r[1])]
                for r in conn.execute(
                    f"SELECT k, id FROM t ORDER BY k ASC, id ASC LIMIT {limit}"
                ).fetchall()
            ]
            uniq = bool(
                conn.execute("SELECT COUNT(*) = COUNT(DISTINCT k) FROM t").fetchone()[0]
            )
            return {"unique_keys": uniq, "top_rows": top_rows}

        raise ValueError(f"Unsupported golden vector category: {cat}")
    finally:
        conn.close()


def _eval_vector_python(vec: dict[str, Any]) -> dict[str, Any]:
    cat = vec["category"]
    if cat == "val3_eq":
        eq = eq_opt(vec["a"], vec["b"])
        neg = k_not(eq)
        return {
            "eq_tag": int(eq),
            "ind3": ind3(eq),
            "not_tag": int(neg),
            "not_ind3": ind3(neg),
        }
    if cat == "val3_logic":
        va = Val3(int(vec["a_tag"]))
        vb = Val3(int(vec["b_tag"]))
        an = k_and(va, vb)
        or_ = k_or(va, vb)
        return {
            "and_tag": int(an),
            "and_ind3": ind3(an),
            "or_tag": int(or_),
            "or_ind3": ind3(or_),
        }
    if cat == "bag_distinct":
        return eval_bag_distinct(vec["multiplicities"])
    if cat == "grain_fanout":
        return eval_join_fanout(vec["facts"], vec["dims"])
    if cat == "two_hop_fanout":
        return eval_two_hop_fanout(vec["facts"], vec["dims1"], vec["dims2"])
    if cat == "left_join_pushdown":
        return eval_left_pushdown(
            int(vec["mode"]), vec["s_vals"], bool(vec["on_matched"]), int(vec["target"])
        )
    if cat == "not_in_vs_not_exists":
        return eval_not_in_vs_not_exists(vec["probe"], vec["subquery_vals"])
    if cat == "count_star_vs_col":
        return eval_count_star_vs_col(vec["col_vals"])
    if cat == "avg_decomp":
        return eval_avg_decomp(
            int(vec["s1"]), int(vec["n1"]), int(vec["s2"]), int(vec["n2"])
        )
    if cat == "order_limit":
        return eval_order_limit(vec["rows"], int(vec["limit"]))
    raise ValueError(f"Unsupported golden vector category: {cat}")


def _eval_vector_cpp(vec: dict[str, Any]) -> dict[str, Any]:
    cat = vec["category"]
    if cat == "val3_eq":
        return native_eval_val3_eq(vec["a"], vec["b"])
    if cat == "val3_logic":
        return native_eval_val3_logic(int(vec["a_tag"]), int(vec["b_tag"]))
    if cat == "bag_distinct":
        return native_eval_bag_distinct(vec["multiplicities"])
    if cat == "grain_fanout":
        res = native_eval_join_fanout(vec["facts"], vec["dims"])
        res.pop("used_avx512", None)
        return res
    if cat == "two_hop_fanout":
        return native_eval_two_hop_fanout(vec["facts"], vec["dims1"], vec["dims2"])
    if cat == "left_join_pushdown":
        return native_eval_left_pushdown(
            int(vec["mode"]), vec["s_vals"], bool(vec["on_matched"]), int(vec["target"])
        )
    if cat == "not_in_vs_not_exists":
        return native_eval_not_in(vec["probe"], vec["subquery_vals"])
    if cat == "count_star_vs_col":
        return native_eval_count_star_vs_col(vec["col_vals"])
    if cat == "avg_decomp":
        return native_eval_avg_decomp(
            int(vec["s1"]), int(vec["n1"]), int(vec["s2"]), int(vec["n2"])
        )
    if cat == "order_limit":
        return native_eval_order_limit(vec["rows"], int(vec["limit"]))
    raise ValueError(f"Unsupported golden vector category: {cat}")


def verify_four_way_golden_vectors(
    vectors_path: Path = DEFAULT_GOLDEN_VECTORS_PATH,
    sha_path: Path = DEFAULT_GOLDEN_SHA256_PATH,
) -> FourWayParityReport:
    """Verify 100% 4-way bit-for-bit parity: Lean 4.37.0 <-> C++20/AVX-512F <-> Python <-> sqlite3."""
    avx512 = native_has_avx512f()
    digest_ok, expected_sha, actual_sha = verify_golden_vectors_digest(vectors_path, sha_path)
    if not digest_ok:
        return FourWayParityReport(
            all_passed=False,
            digest_verified=False,
            expected_sha256=expected_sha,
            actual_sha256=actual_sha,
            native_avx512f=avx512,
            total_vectors=0,
            passed_vectors=0,
            failed_vectors=0,
            records=(),
            error=(
                f"FAIL-CLOSED (ATK-09): golden_vectors.json SHA-256 mismatch "
                f"(expected={expected_sha}, actual={actual_sha})."
            ),
        )

    payload = json.loads(vectors_path.read_text(encoding="utf-8"))
    vectors: list[dict[str, Any]] = payload["vectors"]

    records: list[VectorParityRecord] = []
    passed = 0
    for vec in vectors:
        py_res = _eval_vector_python(vec)
        cpp_res = _eval_vector_cpp(vec)
        sql_res = eval_vector_sqlite(vec)
        keys = sorted(py_res.keys())
        lean_res = {k: vec[k] for k in keys}

        mismatches: list[str] = []
        for k in keys:
            lv, cv, pv, sv = lean_res[k], cpp_res[k], py_res[k], sql_res[k]
            if not (lv == cv == pv == sv):
                mismatches.append(
                    f"{k}: lean={lv!r}, cpp={cv!r}, python={pv!r}, sqlite={sv!r}"
                )
        matched = len(mismatches) == 0
        if matched:
            passed += 1
        records.append(
            VectorParityRecord(
                vector_id=str(vec["id"]),
                category=str(vec["category"]),
                matched=matched,
                lean_expected=lean_res,
                cpp_actual=cpp_res,
                python_actual=py_res,
                sqlite_actual=sql_res,
                mismatches=tuple(mismatches),
            )
        )

    total = len(records)
    failed = total - passed
    return FourWayParityReport(
        all_passed=(failed == 0 and total > 0),
        digest_verified=True,
        expected_sha256=expected_sha,
        actual_sha256=actual_sha,
        native_avx512f=avx512,
        total_vectors=total,
        passed_vectors=passed,
        failed_vectors=failed,
        records=tuple(records),
        error="" if failed == 0 else f"{failed}/{total} vectors failed 4-way parity.",
    )
