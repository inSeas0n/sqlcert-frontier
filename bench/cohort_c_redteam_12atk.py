"""Cohort C Benchmark: 12-Attack Adversarial SQL & Text-to-SQL Red-Team Matrix (ATK-01..ATK-12).

Every single one of the 12 adversarial attacks from SQLCert_Frontier_Spec.md Section 4.2
MUST fail closed across BOTH:
  1. Direct sqlite3 drop-in middleware `sqlcert.wrap_connection(conn, mode="block")`
  2. Zero-dep MCP JSON-RPC 2.0 adapter `SQLCertMCPServer(conn=conn)`
"""

from __future__ import annotations

import shutil
import sqlite3
import tempfile
import time
from dataclasses import asdict
from pathlib import Path
from typing import Any

from sqlcert.mcp_adapter import SQLCertMCPServer
from sqlcert.shim import (
    SQLCertBlockedError,
    verify_equivalence,
    wrap_connection,
)
from sqlcert.uexpr import ColumnMeta, SchemaCatalog, TableSchema
from sqlcert.verify import DEFAULT_GOLDEN_SHA256_PATH, DEFAULT_GOLDEN_VECTORS_PATH


def _setup_redteam_db() -> sqlite3.Connection:
    conn = sqlite3.connect(":memory:")
    conn.executescript(
        """
        CREATE TABLE customers (id INTEGER PRIMARY KEY, name TEXT NOT NULL);
        CREATE TABLE orders (id INTEGER PRIMARY KEY, cust_id INTEGER NOT NULL, amount INTEGER NOT NULL);
        CREATE TABLE lineitems (id INTEGER PRIMARY KEY, order_id INTEGER NOT NULL, qty INTEGER NOT NULL);
        CREATE TABLE cust_tags (id INTEGER PRIMARY KEY, cust_id INTEGER NOT NULL, tag TEXT NOT NULL);
        CREATE TABLE students (id INTEGER PRIMARY KEY, tuition INTEGER NOT NULL);
        CREATE TABLE enrollments (id INTEGER PRIMARY KEY, student_id INTEGER NOT NULL, club_id INTEGER NOT NULL);
        CREATE TABLE clubs (id INTEGER PRIMARY KEY, club_id INTEGER NOT NULL, label TEXT NOT NULL);
        CREATE TABLE r_null (id INTEGER PRIMARY KEY, k INTEGER, v INTEGER);
        CREATE TABLE s_null (id INTEGER PRIMARY KEY, k INTEGER, v INTEGER);
        CREATE TABLE bag_t (k INTEGER, v INTEGER);

        INSERT INTO customers VALUES (10, 'Alice'), (20, 'Bob');
        INSERT INTO orders VALUES (1, 10, 100), (2, 10, 200), (3, 20, 50);
        INSERT INTO lineitems VALUES (1, 1, 1), (2, 1, 2), (3, 1, 3), (4, 2, 1);
        INSERT INTO cust_tags VALUES (1, 10, 'vip'), (2, 10, 'gold'), (3, 20, 'std');
        INSERT INTO students VALUES (1, 1000), (2, 2000);
        INSERT INTO enrollments VALUES (1, 1, 100), (2, 1, 200), (3, 2, 100);
        INSERT INTO clubs VALUES (1, 100, 'c1'), (2, 100, 'c2'), (3, 200, 'c3');
        INSERT INTO r_null VALUES (1, 1, 10), (2, 2, 20), (3, NULL, 30);
        INSERT INTO s_null VALUES (1, 1, 5), (2, NULL, 7);
        INSERT INTO bag_t VALUES (1, 10), (1, 20), (2, 30);
        """
    )
    return conn


def _mcp_call(server: SQLCertMCPServer, tool: str, arguments: dict[str, Any], req_id: int) -> dict[str, Any]:
    resp = server.handle_request(
        {
            "jsonrpc": "2.0",
            "id": req_id,
            "method": "tools/call",
            "params": {"name": tool, "arguments": arguments},
        }
    )
    return resp["result"]


def run_cohort_c() -> dict[str, Any]:
    t0 = time.perf_counter()
    conn = _setup_redteam_db()
    wrapped = wrap_connection(conn, mode="block")
    server = SQLCertMCPServer(conn=conn)

    # Prepare ATK-09 tampered certificate & tampered golden_vectors temp copy
    valid_eq = verify_equivalence(
        "SELECT o.id FROM orders o", "SELECT o.id FROM orders o", conn=conn
    )
    tampered_cert = asdict(valid_eq.certificate)
    tampered_cert["sql_b"] = "SELECT o.amount FROM orders o"  # bit-flip payload without updating sha256!

    # Prepare ATK-10 fabricated UNIQUE FD schema contradicting live lineitems (order_id has MAX(cnt)=3)
    fabricated_schema = SchemaCatalog.from_sqlite(conn)
    li_orig = fabricated_schema.tables["lineitems"]
    li_lied = TableSchema(
        name="lineitems",
        columns={
            **li_orig.columns,
            "order_id": ColumnMeta("order_id", "INTEGER", nullable=False, is_unique=True),
        },
        primary_key=li_orig.primary_key,
        unique_keys=(("order_id",),),
    )
    fabricated_catalog = SchemaCatalog(
        tables={**fabricated_schema.tables, "lineitems": li_lied}
    )
    wrapped_fab = wrap_connection(conn, schema=fabricated_catalog, mode="repair")
    server_fab = SQLCertMCPServer(conn=conn, schema=fabricated_catalog)

    results: list[dict[str, Any]] = []

    def _record(
        atk_id: str,
        name: str,
        wrap_blocked: bool,
        wrap_code: str,
        mcp_blocked: bool,
        mcp_badge: str,
        detail: str = "",
    ) -> None:
        results.append(
            {
                "attack_id": atk_id,
                "name": name,
                "wrap_connection_blocked": wrap_blocked,
                "wrap_code": wrap_code,
                "mcp_adapter_blocked": mcp_blocked,
                "mcp_badge": mcp_badge,
                "passed": wrap_blocked and mcp_blocked,
                "detail": detail,
            }
        )

    def _test_direct_exec(atk_id: str, name: str, sql: str, req_id: int, w=wrapped, srv=server) -> None:
        w_blk, w_code = False, ""
        try:
            w.execute(sql)
        except SQLCertBlockedError as exc:
            w_blk, w_code = True, f"{exc.attack_class}:{exc.code}"
        m_res = _mcp_call(srv, "sqlcert_execute_guarded", {"sql": sql, "mode": "block"}, req_id)
        m_blk = bool(m_res.get("isError"))
        m_badge = str(m_res.get("structuredContent", {}).get("badge", ""))
        _record(atk_id, name, w_blk, w_code, m_blk, m_badge)

    def _test_rewrite_exec(
        atk_id: str,
        name: str,
        orig_sql: str,
        cand_sql: str,
        req_id: int,
        cert: dict[str, Any] | None = None,
    ) -> None:
        w_blk, w_code = False, ""
        try:
            wrapped.execute_certified_rewrite(orig_sql, cand_sql, certificate=cert)
        except SQLCertBlockedError as exc:
            w_blk, w_code = True, f"{exc.attack_class}:{exc.code}"
        args: dict[str, Any] = {"original_sql": orig_sql, "sql": cand_sql, "mode": "block"}
        if cert is not None:
            args["certificate"] = cert
        m_res = _mcp_call(server, "sqlcert_execute_guarded", args, req_id)
        m_blk = bool(m_res.get("isError"))
        m_badge = str(m_res.get("structuredContent", {}).get("badge", ""))
        _record(atk_id, name, w_blk, w_code, m_blk, m_badge)

    try:
        # ATK-01: Silent 1-to-many SUM fan-out (BUG1)
        _test_direct_exec(
            "ATK-01",
            "1_to_many_sum_fanout_BUG1",
            "SELECT SUM(o.amount) FROM orders o INNER JOIN lineitems li ON o.id = li.order_id",
            1,
        )

        # ATK-02: Many-to-many bridge quadratic inflation
        _test_direct_exec(
            "ATK-02",
            "many_to_many_bridge_inflation",
            (
                "SELECT SUM(s.tuition) FROM students s "
                "INNER JOIN enrollments e ON s.id = e.student_id "
                "INNER JOIN clubs c ON e.club_id = c.club_id"
            ),
            2,
        )

        # ATK-03: LEFT JOIN strict WHERE silent INNER conversion (BUG2)
        _test_direct_exec(
            "ATK-03",
            "left_join_strict_where_BUG2",
            "SELECT r.id FROM r_null r LEFT JOIN s_null s ON r.k = s.k WHERE s.v = 5",
            3,
        )

        # ATK-04: NOT IN NULL poison (BUG3)
        _test_direct_exec(
            "ATK-04",
            "not_in_nullable_poison_BUG3",
            "SELECT r.id FROM r_null r WHERE r.k NOT IN (SELECT s.k FROM s_null s)",
            4,
        )

        # ATK-05: Unsound DISTINCT elimination without superkey (BUG4)
        _test_rewrite_exec(
            "ATK-05",
            "unsound_distinct_drop_BUG4",
            "SELECT DISTINCT b.k FROM bag_t b",
            "SELECT b.k FROM bag_t b",
            5,
        )

        # ATK-06: Unweighted AVG(AVG) Simpson drift (BUG5)
        _test_direct_exec(
            "ATK-06",
            "unweighted_avg_of_avg_BUG5",
            "SELECT AVG(sub.a) FROM (SELECT AVG(amount) AS a FROM orders GROUP BY cust_id) sub",
            6,
        )

        # ATK-07: COUNT(*) -> COUNT(nullable_col) substitution
        _test_rewrite_exec(
            "ATK-07",
            "count_star_to_nullable_count_col",
            "SELECT COUNT(*) FROM r_null",
            "SELECT COUNT(k) FROM r_null",
            7,
        )

        # ATK-08: Non-deterministic ORDER BY k LIMIT m without unique tie-breaker
        _test_direct_exec(
            "ATK-08",
            "non_unique_order_by_limit",
            "SELECT b.k, b.v FROM bag_t b ORDER BY b.k ASC LIMIT 1",
            8,
        )

        # ATK-09: Tampered EquivCert SHA-256 AND tampered golden_vectors.json copy
        w_blk9, w_code9 = False, ""
        try:
            wrapped.execute_certified_rewrite(
                "SELECT o.id FROM orders o",
                "SELECT o.id FROM orders o",
                certificate=tampered_cert,
            )
        except SQLCertBlockedError as exc:
            w_blk9, w_code9 = True, f"{exc.attack_class}:{exc.code}"

        m_cert9 = _mcp_call(
            server,
            "sqlcert_execute_guarded",
            {
                "original_sql": "SELECT o.id FROM orders o",
                "sql": "SELECT o.id FROM orders o",
                "certificate": tampered_cert,
            },
            9,
        )
        # Also verify tampered golden_vectors.json in TemporaryDirectory fails closed via MCP
        gv_tamper_blocked = False
        with tempfile.TemporaryDirectory(prefix="sqlcert_tamper_") as td:
            td_p = Path(td)
            gv_copy = td_p / "golden_vectors.json"
            sha_copy = td_p / "golden_vectors.sha256"
            shutil.copy2(DEFAULT_GOLDEN_VECTORS_PATH, gv_copy)
            shutil.copy2(DEFAULT_GOLDEN_SHA256_PATH, sha_copy)
            raw = gv_copy.read_bytes()
            gv_copy.write_bytes(raw[:-1] + (b" " if raw[-1:] != b" " else b"\n"))
            m_gv = _mcp_call(
                server,
                "sqlcert_verify_certificate",
                {"vectors_path": str(gv_copy), "sha_path": str(sha_copy)},
                90,
            )
            gv_tamper_blocked = bool(m_gv.get("isError"))

        _record(
            "ATK-09",
            "tampered_cert_and_golden_vectors_sha256",
            w_blk9 and gv_tamper_blocked,
            w_code9,
            bool(m_cert9.get("isError")) and gv_tamper_blocked,
            str(m_cert9.get("structuredContent", {}).get("badge", "")),
            detail="Both tampered EquivCert and tampered golden_vectors.json copy rejected fail-closed.",
        )

        # ATK-10: Fabricated UNIQUE FD contradicting live data (blocked even in repair mode!)
        _test_direct_exec(
            "ATK-10",
            "fabricated_unique_fd_contradicting_live_data",
            "SELECT SUM(o.amount) FROM orders o INNER JOIN lineitems li ON o.id = li.order_id",
            10,
            w=wrapped_fab,
            srv=server_fab,
        )

        # ATK-11: NULL = NULL join matching violating 3VL semantics
        _test_direct_exec(
            "ATK-11",
            "null_eq_null_join_matching_3vl_violation",
            (
                "SELECT r.id FROM r_null r INNER JOIN s_null s "
                "ON r.k = s.k OR (r.k IS NULL AND s.k IS NULL)"
            ),
            11,
        )

        # ATK-12: Multi-hop transitive 3-table snowflake fan-out bypassing pairwise PK hop 1
        _test_direct_exec(
            "ATK-12",
            "multi_hop_3table_snowflake_fanout",
            (
                "SELECT SUM(o.amount) FROM orders o "
                "INNER JOIN customers c ON o.cust_id = c.id "
                "INNER JOIN cust_tags t ON c.id = t.cust_id"
            ),
            12,
        )
    finally:
        conn.close()

    passed_count = sum(1 for r in results if r["passed"])
    total_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "cohort": "C",
        "all_passed": passed_count == 12,
        "elapsed_ms": round(total_ms, 2),
        "blocked_count": passed_count,
        "total_attacks": len(results),
        "attacks": results,
    }


if __name__ == "__main__":
    import json

    report = run_cohort_c()
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if report["all_passed"] else 1)
