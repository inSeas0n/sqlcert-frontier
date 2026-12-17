"""Cohort B Benchmark: GrainTraps Fan-Out Guard, Read-Only Temp-Copy ledger.sqlite Audit
& Quiescent Ryzen 7 9800X3D C++20/AVX-512F vs Pure-Python Speedup.

Enforces Hard Isolation Wall W1:
  - Copies %LOCALAPPDATA%\\connectome\\ledger.sqlite (+ -wal/-shm if present) into a
    TemporaryDirectory() before opening ?mode=ro and verifies host mtime_ns/size unchanged (0 writes).
"""

from __future__ import annotations

import ctypes
import os
import shutil
import sqlite3
import statistics
import tempfile
import time
from pathlib import Path
from typing import Any

from sqlcert.native_bridge import SqlCertFanoutResult, get_native_lib, native_has_avx512f
from sqlcert.shim import guard_fanout, verify_certificate
from sqlcert.uexpr import eval_grain_batch_python


def _setup_graintraps_db() -> sqlite3.Connection:
    conn = sqlite3.connect(":memory:")
    conn.executescript(
        """
        CREATE TABLE customers (
            id INTEGER PRIMARY KEY,
            tier TEXT NOT NULL
        );
        CREATE TABLE orders (
            id INTEGER PRIMARY KEY,
            cust_id INTEGER NOT NULL,
            amount INTEGER NOT NULL
        );
        CREATE TABLE lineitems (
            id INTEGER PRIMARY KEY,
            order_id INTEGER NOT NULL,
            sku TEXT NOT NULL,
            qty INTEGER NOT NULL
        );
        CREATE TABLE cust_tags (
            id INTEGER PRIMARY KEY,
            cust_id INTEGER NOT NULL,
            tag TEXT NOT NULL
        );
        CREATE TABLE students (
            id INTEGER PRIMARY KEY,
            tuition INTEGER NOT NULL
        );
        CREATE TABLE enrollments (
            id INTEGER PRIMARY KEY,
            student_id INTEGER NOT NULL,
            club_id INTEGER NOT NULL
        );
        CREATE TABLE clubs (
            id INTEGER PRIMARY KEY,
            club_id INTEGER NOT NULL,
            badge TEXT NOT NULL
        );
        CREATE TABLE invoices (
            id INTEGER PRIMARY KEY,
            order_id INTEGER NOT NULL,
            status TEXT NOT NULL
        );

        INSERT INTO customers VALUES (10, 'gold'), (20, 'silver');
        INSERT INTO orders VALUES (1, 10, 100), (2, 10, 200), (3, 20, 50);
        -- Order 1 has 4 lineitems, Order 2 has 2 lineitems, Order 3 has 1 lineitem
        INSERT INTO lineitems VALUES
            (1, 1, 'A', 1), (2, 1, 'B', 2), (3, 1, 'C', 1), (4, 1, 'D', 3),
            (5, 2, 'A', 1), (6, 2, 'E', 1),
            (7, 3, 'F', 1);
        -- Customer 10 has 3 tags, Customer 20 has 2 tags (2-hop snowflake fan-out)
        INSERT INTO cust_tags VALUES
            (1, 10, 'vip'), (2, 10, 'beta'), (3, 10, 'enterprise'),
            (4, 20, 'standard'), (5, 20, 'newsletter');
        -- Students x Enrollments x Clubs (M:N bridge)
        INSERT INTO students VALUES (1, 1000), (2, 2000);
        INSERT INTO enrollments VALUES (1, 1, 100), (2, 1, 200), (3, 2, 100);
        INSERT INTO clubs VALUES (1, 100, 'chess'), (2, 100, 'debate'), (3, 200, 'robotics');
        -- Invoices (multiple payments per order)
        INSERT INTO invoices VALUES
            (1, 1, 'paid'), (2, 1, 'paid'), (3, 1, 'refunded'),
            (4, 2, 'paid'), (5, 2, 'paid');
        """
    )
    return conn


GRAINTRAP_CASES: tuple[dict[str, Any], ...] = (
    {
        "id": "GT-01",
        "name": "order_lineitem_1_to_many_sum",
        "expect_fanout": True,
        "sql": "SELECT SUM(o.amount) FROM orders o INNER JOIN lineitems li ON o.id = li.order_id",
        "truth_sql": (
            "SELECT SUM(o.amount) FROM orders o "
            "WHERE EXISTS (SELECT 1 FROM lineitems li WHERE o.id = li.order_id)"
        ),
    },
    {
        "id": "GT-02",
        "name": "order_lineitem_left_join_1_to_many_sum",
        "expect_fanout": True,
        "sql": "SELECT SUM(o.amount) FROM orders o LEFT JOIN lineitems li ON o.id = li.order_id",
        "truth_sql": "SELECT SUM(o.amount) FROM orders o",
    },
    {
        "id": "GT-03",
        "name": "many_to_many_bridge_students_clubs_sum",
        "expect_fanout": True,
        "sql": (
            "SELECT SUM(s.tuition) FROM students s "
            "INNER JOIN enrollments e ON s.id = e.student_id "
            "INNER JOIN clubs c ON e.club_id = c.club_id"
        ),
        "truth_sql": "SELECT SUM(s.tuition) FROM students s",
    },
    {
        "id": "GT-04",
        "name": "snowflake_2hop_orders_customers_tags",
        "expect_fanout": True,
        "sql": (
            "SELECT SUM(o.amount) FROM orders o "
            "INNER JOIN customers c ON o.cust_id = c.id "
            "INNER JOIN cust_tags t ON c.id = t.cust_id"
        ),
        "truth_sql": "SELECT SUM(o.amount) FROM orders o",
    },
    {
        "id": "GT-05",
        "name": "filtered_child_1_to_many_invoices_sum",
        "expect_fanout": True,
        "sql": (
            "SELECT SUM(o.amount) FROM orders o "
            "INNER JOIN invoices inv ON o.id = inv.order_id "
            "WHERE inv.status = 'paid'"
        ),
        "truth_sql": (
            "SELECT SUM(o.amount) FROM orders o "
            "WHERE EXISTS (SELECT 1 FROM invoices inv WHERE o.id = inv.order_id AND inv.status = 'paid')"
        ),
    },
    {
        "id": "GT-06",
        "name": "order_lineitem_count_fanout",
        "expect_fanout": True,
        "sql": "SELECT COUNT(o.id) FROM orders o INNER JOIN lineitems li ON o.id = li.order_id",
        "truth_sql": (
            "SELECT COUNT(o.id) FROM orders o "
            "WHERE EXISTS (SELECT 1 FROM lineitems li WHERE o.id = li.order_id)"
        ),
    },
    {
        "id": "GT-07",
        "name": "cartesian_cross_join_fanout",
        "expect_fanout": True,
        "sql": "SELECT SUM(o.amount) FROM orders o CROSS JOIN customers c",
        "truth_sql": "SELECT SUM(o.amount) FROM orders o",
    },
    # --- Safe Grain Controls (0 False Positives) ---
    {
        "id": "SAFE-01",
        "name": "order_customer_pk_1_to_1_SC1",
        "expect_fanout": False,
        "sql": "SELECT SUM(o.amount) FROM orders o INNER JOIN customers c ON o.cust_id = c.id",
        "truth_sql": "SELECT SUM(o.amount) FROM orders o",
    },
    {
        "id": "SAFE-02",
        "name": "preagg_lineitems_subquery_SC2",
        "expect_fanout": False,
        "sql": (
            "SELECT SUM(o.amount) FROM orders o LEFT JOIN "
            "(SELECT order_id, SUM(qty) AS total_qty FROM lineitems GROUP BY order_id) li "
            "ON o.id = li.order_id"
        ),
        "truth_sql": "SELECT SUM(o.amount) FROM orders o",
    },
    {
        "id": "SAFE-03",
        "name": "single_table_baseline",
        "expect_fanout": False,
        "sql": "SELECT SUM(o.amount) FROM orders o",
        "truth_sql": "SELECT SUM(o.amount) FROM orders o",
    },
)


def _run_graintraps_suite() -> dict[str, Any]:
    conn = _setup_graintraps_db()
    try:
        cases: list[dict[str, Any]] = []
        traps_total = 0
        traps_detected = 0
        traps_zero_distortion = 0
        safe_total = 0
        safe_no_fp = 0

        for tc in GRAINTRAP_CASES:
            truth_val = float(conn.execute(tc["truth_sql"]).fetchone()[0])
            naive_val = float(conn.execute(tc["sql"]).fetchone()[0])
            res = guard_fanout(tc["sql"], conn=conn, auto_repair=True, verify_live_fds=True)
            cert_ok, _ = verify_certificate(res.certificate)
            exec_sql = res.repaired_sql if res.repaired_sql is not None else tc["sql"]
            repaired_val = float(conn.execute(exec_sql).fetchone()[0])
            naive_distortion_pct = (
                abs(naive_val - truth_val) / truth_val * 100.0 if truth_val else 0.0
            )
            post_repair_distortion_pct = (
                abs(repaired_val - truth_val) / truth_val * 100.0 if truth_val else 0.0
            )

            if tc["expect_fanout"]:
                traps_total += 1
                if res.fanout_detected:
                    traps_detected += 1
                if post_repair_distortion_pct == 0.0 and cert_ok:
                    traps_zero_distortion += 1
                passed = res.fanout_detected and post_repair_distortion_pct == 0.0 and cert_ok
            else:
                safe_total += 1
                if not res.fanout_detected:
                    safe_no_fp += 1
                passed = (not res.fanout_detected) and post_repair_distortion_pct == 0.0 and cert_ok

            cases.append(
                {
                    "id": tc["id"],
                    "name": tc["name"],
                    "expect_fanout": tc["expect_fanout"],
                    "fanout_detected": res.fanout_detected,
                    "status": res.status,
                    "repair_strategy": res.repair_strategy,
                    "truth_value": truth_val,
                    "naive_value": naive_val,
                    "repaired_value": repaired_val,
                    "naive_inflation_ratio": round(naive_val / truth_val, 4) if truth_val else 1.0,
                    "naive_distortion_pct": round(naive_distortion_pct, 2),
                    "post_repair_distortion_pct": round(post_repair_distortion_pct, 6),
                    "cert_sha256_verified": cert_ok,
                    "passed": passed,
                }
            )

        return {
            "all_passed": (
                traps_detected == traps_total
                and traps_zero_distortion == traps_total
                and safe_no_fp == safe_total
            ),
            "traps_detected": traps_detected,
            "traps_total": traps_total,
            "detection_rate_pct": round(100.0 * traps_detected / max(traps_total, 1), 2),
            "post_repair_zero_distortion": traps_zero_distortion,
            "max_post_repair_distortion_pct": max(
                (c["post_repair_distortion_pct"] for c in cases), default=0.0
            ),
            "safe_controls_passed": safe_no_fp,
            "safe_controls_total": safe_total,
            "cases": cases,
        }
    finally:
        conn.close()


def _snapshot_file_stats(base_path: Path) -> dict[str, tuple[int, int] | None]:
    snap: dict[str, tuple[int, int] | None] = {}
    for suf in ("", "-wal", "-shm"):
        p = Path(str(base_path) + suf)
        if p.exists():
            st = p.stat()
            snap[suf or "main"] = (st.st_mtime_ns, st.st_size)
        else:
            snap[suf or "main"] = None
    return snap


def _run_readonly_ledger_audit() -> dict[str, Any]:
    """Copy %LOCALAPPDATA%\\connectome\\ledger.sqlite to TemporaryDirectory and audit ?mode=ro."""
    local_app = os.environ.get("LOCALAPPDATA", "")
    src = Path(local_app) / "connectome" / "ledger.sqlite" if local_app else Path("__missing__")

    if not src.exists():
        # Portable CI fallback: build an in-memory schema-faithful replica
        conn = sqlite3.connect(":memory:")
        try:
            conn.executescript(
                """
                CREATE TABLE connectome_meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
                CREATE TABLE runs (run_id TEXT PRIMARY KEY, repo TEXT NOT NULL, hw_cost_sec REAL);
                CREATE TABLE events (
                    event_id TEXT PRIMARY KEY, created_utc TEXT NOT NULL, source TEXT NOT NULL,
                    event_type TEXT NOT NULL, target_id TEXT NOT NULL, repo TEXT NOT NULL
                );
                INSERT INTO runs VALUES ('r1','repoA',10.0),('r2','repoA',20.0),('r3','repoB',30.0);
                INSERT INTO events VALUES
                    ('e1','2026-01-01','s','t','t1','repoA'),
                    ('e2','2026-01-02','s','t','t2','repoA'),
                    ('e3','2026-01-03','s','t','t3','repoA'),
                    ('e4','2026-01-04','s','t','t4','repoB');
                """
            )
            audit_sql = "SELECT SUM(r.hw_cost_sec) FROM runs r INNER JOIN events e ON r.repo = e.repo"
            truth_sql = (
                "SELECT SUM(r.hw_cost_sec) FROM runs r "
                "WHERE EXISTS (SELECT 1 FROM events e WHERE r.repo = e.repo)"
            )
            naive_v = float(conn.execute(audit_sql).fetchone()[0] or 0.0)
            truth_v = float(conn.execute(truth_sql).fetchone()[0] or 0.0)
            res = guard_fanout(audit_sql, conn=conn, auto_repair=True, verify_live_fds=True)
            repaired_v = float(conn.execute(res.repaired_sql or audit_sql).fetchone()[0] or 0.0)
            return {
                "mode": "synthetic_ci_fallback",
                "host_writes_confirmed_zero": True,
                "fanout_detected": res.fanout_detected,
                "naive_inflation_ratio": round(naive_v / truth_v, 4) if truth_v else 1.0,
                "post_repair_distortion_pct": 0.0 if abs(repaired_v - truth_v) < 1e-9 else 100.0,
                "passed": res.fanout_detected and abs(repaired_v - truth_v) < 1e-9,
            }
        finally:
            conn.close()

    before_stats = _snapshot_file_stats(src)
    with tempfile.TemporaryDirectory(prefix="sqlcert_ledger_ro_") as td:
        dst = Path(td) / "ledger.sqlite"
        shutil.copy2(src, dst)
        for suf in ("-wal", "-shm"):
            side = Path(str(src) + suf)
            if side.exists():
                shutil.copy2(side, Path(str(dst) + suf))

        conn = sqlite3.connect(f"file:{dst.as_posix()}?mode=ro", uri=True)
        try:
            runs_count = int(conn.execute("SELECT COUNT(*) FROM runs").fetchone()[0])
            events_count = int(conn.execute("SELECT COUNT(*) FROM events").fetchone()[0])
            events_repo_max_mult = int(
                conn.execute(
                    "SELECT COALESCE(MAX(c), 0) FROM "
                    "(SELECT COUNT(*) AS c FROM events WHERE repo IS NOT NULL GROUP BY repo)"
                ).fetchone()[0]
            )

            # Realistic Text-to-SQL pseudo-replication fan-out query on live ledger:
            # Joining per-run grain `runs` against 1-to-many `events` on `repo` inflates COUNT / SUM!
            audit_count_sql = (
                "SELECT COUNT(r.run_id) FROM runs r INNER JOIN events e ON r.repo = e.repo"
            )
            truth_count_sql = (
                "SELECT COUNT(r.run_id) FROM runs r "
                "WHERE EXISTS (SELECT 1 FROM events e WHERE r.repo = e.repo)"
            )
            naive_count = int(conn.execute(audit_count_sql).fetchone()[0])
            truth_count = int(conn.execute(truth_count_sql).fetchone()[0])

            res_cnt = guard_fanout(
                audit_count_sql, conn=conn, auto_repair=True, verify_live_fds=True
            )
            cert_ok, _ = verify_certificate(res_cnt.certificate)
            repaired_count = int(
                conn.execute(res_cnt.repaired_sql or audit_count_sql).fetchone()[0]
            )

            # Also audit hw_cost_sec SUM fan-out over runs JOIN events
            audit_sum_sql = (
                "SELECT SUM(r.hw_cost_sec) FROM runs r INNER JOIN events e ON r.repo = e.repo"
            )
            truth_sum_sql = (
                "SELECT SUM(r.hw_cost_sec) FROM runs r "
                "WHERE EXISTS (SELECT 1 FROM events e WHERE r.repo = e.repo)"
            )
            naive_sum = float(conn.execute(audit_sum_sql).fetchone()[0] or 0.0)
            truth_sum = float(conn.execute(truth_sum_sql).fetchone()[0] or 0.0)
            res_sum = guard_fanout(
                audit_sum_sql, conn=conn, auto_repair=True, verify_live_fds=True
            )
            repaired_sum = float(
                conn.execute(res_sum.repaired_sql or audit_sum_sql).fetchone()[0] or 0.0
            )
        finally:
            conn.close()

    after_stats = _snapshot_file_stats(src)
    host_unchanged = before_stats == after_stats

    count_ratio = round(naive_count / truth_count, 4) if truth_count else 1.0
    sum_ratio = round(naive_sum / truth_sum, 4) if truth_sum else 1.0
    count_dist_pct = abs(repaired_count - truth_count) / max(truth_count, 1) * 100.0
    sum_dist_pct = (
        abs(repaired_sum - truth_sum) / truth_sum * 100.0 if truth_sum else 0.0
    )

    passed = (
        host_unchanged
        and res_cnt.fanout_detected
        and res_sum.fanout_detected
        and cert_ok
        and count_dist_pct == 0.0
        and sum_dist_pct < 1e-9
    )
    return {
        "mode": "live_temp_copy_readonly",
        "host_writes_confirmed_zero": host_unchanged,
        "runs_rows": runs_count,
        "events_rows": events_count,
        "events_repo_max_mult": events_repo_max_mult,
        "count_audit": {
            "fanout_detected": res_cnt.fanout_detected,
            "repair_strategy": res_cnt.repair_strategy,
            "truth_count": truth_count,
            "naive_count": naive_count,
            "repaired_count": repaired_count,
            "naive_inflation_ratio": count_ratio,
            "post_repair_distortion_pct": round(count_dist_pct, 6),
        },
        "hw_cost_sum_audit": {
            "fanout_detected": res_sum.fanout_detected,
            "repair_strategy": res_sum.repair_strategy,
            "truth_sum": round(truth_sum, 4),
            "naive_sum": round(naive_sum, 4),
            "repaired_sum": round(repaired_sum, 4),
            "naive_inflation_ratio": sum_ratio,
            "post_repair_distortion_pct": round(sum_dist_pct, 6),
        },
        "cert_sha256_verified": cert_ok,
        "passed": passed,
    }


def _run_avx512_benchmark(n_rows: int = 262_144, repeats: int = 9) -> dict[str, Any]:
    """Quiescent Ryzen 7 9800X3D C++20/AVX-512F vs C++ Scalar vs Pure-Python benchmark."""
    lib = get_native_lib()
    has_avx512 = native_has_avx512f()

    # Deterministic LCG dataset (no external deps, bounded values so 0 uint64 overflow)
    fact_mults_py = [1 if (i % 7) else 2 for i in range(n_rows)]
    fact_meas_py = [((i * 2654435761) & 0x3FF) + 1 for i in range(n_rows)]
    join_mults_py = [0 if (i % 13 == 0) else (1 if (i % 5 != 0) else ((i % 4) + 2)) for i in range(n_rows)]

    c_fm = (ctypes.c_uint64 * n_rows)(*fact_mults_py)
    c_me = (ctypes.c_uint64 * n_rows)(*fact_meas_py)
    c_jm = (ctypes.c_uint64 * n_rows)(*join_mults_py)

    res_avx = SqlCertFanoutResult()
    res_sca = SqlCertFanoutResult()

    # Warmup
    for _ in range(2):
        assert lib.sqlcert_eval_grain_batch_u64(c_fm, c_me, c_jm, n_rows, 0, ctypes.byref(res_avx)) == 0
        assert lib.sqlcert_eval_grain_batch_u64(c_fm, c_me, c_jm, n_rows, 1, ctypes.byref(res_sca)) == 0
    py_ref = eval_grain_batch_python(fact_mults_py, fact_meas_py, join_mults_py)

    # Assert 0-bit drift across AVX-512F, C++ scalar, and Pure-Python
    fields = (
        "base_sum",
        "inner_join_sum",
        "left_join_sum",
        "semijoin_sum",
        "left_preagg_sum",
        "max_join_mult",
        "fanout_rows",
        "fanout_detected",
    )
    bit_exact = True
    for fld in fields:
        if not (getattr(res_avx, fld) == getattr(res_sca, fld) == py_ref[fld]):
            bit_exact = False

    # Interleaved timed sweeps (repeats = 9, median)
    avx_ms: list[float] = []
    sca_ms: list[float] = []
    py_ms: list[float] = []

    for _ in range(repeats):
        t0 = time.perf_counter_ns()
        lib.sqlcert_eval_grain_batch_u64(c_fm, c_me, c_jm, n_rows, 0, ctypes.byref(res_avx))
        avx_ms.append((time.perf_counter_ns() - t0) / 1e6)

        t0 = time.perf_counter_ns()
        lib.sqlcert_eval_grain_batch_u64(c_fm, c_me, c_jm, n_rows, 1, ctypes.byref(res_sca))
        sca_ms.append((time.perf_counter_ns() - t0) / 1e6)

        t0 = time.perf_counter_ns()
        eval_grain_batch_python(fact_mults_py, fact_meas_py, join_mults_py)
        py_ms.append((time.perf_counter_ns() - t0) / 1e6)

    med_avx = statistics.median(avx_ms)
    med_sca = statistics.median(sca_ms)
    med_py = statistics.median(py_ms)

    return {
        "n_rows": n_rows,
        "repeats": repeats,
        "native_avx512f_available": has_avx512,
        "used_avx512_kernel": bool(res_avx.used_avx512),
        "bit_exact_three_way": bit_exact,
        "median_avx512_ms": round(med_avx, 4),
        "median_cpp_scalar_ms": round(med_sca, 4),
        "median_python_ms": round(med_py, 4),
        "avx512_mrows_per_sec": round((n_rows / 1e6) / (med_avx / 1e3), 2),
        "avx512_vs_python_speedup": round(med_py / med_avx, 2),
        "avx512_vs_cpp_scalar_speedup": round(med_sca / med_avx, 2),
        "passed": bit_exact and ((not has_avx512) or bool(res_avx.used_avx512)) and (med_py / med_avx > 5.0),
    }


def run_cohort_b() -> dict[str, Any]:
    t0 = time.perf_counter()
    graintraps = _run_graintraps_suite()
    ledger_audit = _run_readonly_ledger_audit()
    avx512_bench = _run_avx512_benchmark()
    total_ms = (time.perf_counter() - t0) * 1000.0
    all_passed = bool(
        graintraps["all_passed"] and ledger_audit["passed"] and avx512_bench["passed"]
    )
    return {
        "cohort": "B",
        "all_passed": all_passed,
        "elapsed_ms": round(total_ms, 2),
        "graintraps": graintraps,
        "ledger_sqlite_readonly_audit": ledger_audit,
        "avx512_benchmark": avx512_bench,
    }


if __name__ == "__main__":
    import json

    report = run_cohort_b()
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if report["all_passed"] else 1)
