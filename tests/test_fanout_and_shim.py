"""Grain-Aware Fan-Out Guard, Drop-In sqlite3 Middleware & Cohort B Integration Tests."""

from __future__ import annotations

import sqlite3

import pytest

from bench.cohort_b_fanout_ledger_avx512 import run_cohort_b
from sqlcert.shim import SQLCertBlockedError, wrap_connection
from sqlcert.uexpr import ColumnMeta, SchemaCatalog, TableSchema


def _make_orders_conn() -> sqlite3.Connection:
    conn = sqlite3.connect(":memory:")
    conn.executescript(
        """
        CREATE TABLE orders (id INTEGER PRIMARY KEY, amount INTEGER NOT NULL);
        CREATE TABLE lineitems (id INTEGER PRIMARY KEY, order_id INTEGER NOT NULL, qty INTEGER NOT NULL);
        INSERT INTO orders VALUES (1, 100), (2, 200);
        INSERT INTO lineitems VALUES (1, 1, 1), (2, 1, 1), (3, 1, 1), (4, 2, 1);
        """
    )
    return conn


def test_wrap_connection_block_and_repair_modes() -> None:
    conn = _make_orders_conn()
    try:
        fanout_sql = "SELECT SUM(o.amount) FROM orders o INNER JOIN lineitems li ON o.id = li.order_id"

        # Block mode must raise SQLCertBlockedError (ATK-01)
        w_block = wrap_connection(conn, mode="block")
        with pytest.raises(SQLCertBlockedError) as exc_info:
            w_block.execute(fanout_sql)
        assert exc_info.value.attack_class == "ATK-01"

        # Repair mode must auto-repair via SC2 semi-join squash to exact ground truth 300
        w_repair = wrap_connection(conn, mode="repair")
        val = w_repair.execute(fanout_sql).fetchone()[0]
        assert val == 300
        assert w_repair.last_audit is not None
        assert w_repair.last_audit.status == "REPAIRED"
    finally:
        conn.close()


def test_fabricated_fd_blocked_even_in_repair_mode() -> None:
    conn = _make_orders_conn()
    try:
        base = SchemaCatalog.from_sqlite(conn)
        li = base.tables["lineitems"]
        lied = TableSchema(
            name="lineitems",
            columns={
                **li.columns,
                "order_id": ColumnMeta("order_id", "INTEGER", nullable=False, is_unique=True),
            },
            primary_key=li.primary_key,
            unique_keys=(("order_id",),),
        )
        fake_schema = SchemaCatalog(tables={**base.tables, "lineitems": lied})
        w = wrap_connection(conn, schema=fake_schema, mode="repair")
        with pytest.raises(SQLCertBlockedError) as exc_info:
            w.execute(
                "SELECT SUM(o.amount) FROM orders o INNER JOIN lineitems li ON o.id = li.order_id"
            )
        assert exc_info.value.attack_class == "ATK-10"
    finally:
        conn.close()


def test_cohort_b_graintraps_ledger_readonly_and_avx512() -> None:
    rep = run_cohort_b()
    assert rep["all_passed"] is True
    assert rep["graintraps"]["detection_rate_pct"] == 100.0
    assert rep["graintraps"]["max_post_repair_distortion_pct"] == 0.0
    assert rep["ledger_sqlite_readonly_audit"]["host_writes_confirmed_zero"] is True
    assert rep["ledger_sqlite_readonly_audit"]["passed"] is True
    assert rep["avx512_benchmark"]["bit_exact_three_way"] is True
    assert rep["avx512_benchmark"]["avx512_vs_python_speedup"] > 5.0
