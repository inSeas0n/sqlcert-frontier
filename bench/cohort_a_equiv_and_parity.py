"""Cohort A Benchmark: 4-Way Semantic-Fidelity Parity + 24 SQLution/VeriEQL Pairs.

Verifies:
  1. 100% 4-way bit-for-bit parity (Lean 4.37.0 <-> C++20/AVX-512F DLL <-> Python <-> sqlite3)
     across all 35 golden vectors emitted by EmitGoldenVectors.lean + SHA-256 verification.
  2. 24/24 SQLution/VeriEQL SQL equivalence & non-equivalence benchmark pairs
     (12 proved equivalent + 12 counterexample-confirmed on live sqlite3).
"""

from __future__ import annotations

import time
from dataclasses import asdict
from typing import Any

from sqlcert.shim import verify_certificate, verify_equivalence
from sqlcert.uexpr import ColumnMeta, SchemaCatalog, TableSchema
from sqlcert.verify import verify_four_way_golden_vectors


def _build_cohort_a_schema() -> SchemaCatalog:
    orders = TableSchema(
        name="orders",
        columns={
            "id": ColumnMeta("id", "INTEGER", nullable=False, is_pk=True),
            "cust_id": ColumnMeta("cust_id", "INTEGER", nullable=False),
            "amount": ColumnMeta("amount", "INTEGER", nullable=False),
        },
        primary_key=("id",),
        grain_key=("id",),
    )
    customers = TableSchema(
        name="customers",
        columns={
            "id": ColumnMeta("id", "INTEGER", nullable=False, is_pk=True),
            "tier": ColumnMeta("tier", "INTEGER", nullable=False),
        },
        primary_key=("id",),
        grain_key=("id",),
    )
    lineitems = TableSchema(
        name="lineitems",
        columns={
            "id": ColumnMeta("id", "INTEGER", nullable=False, is_pk=True),
            "order_id": ColumnMeta("order_id", "INTEGER", nullable=False),
            "qty": ColumnMeta("qty", "INTEGER", nullable=False),
        },
        primary_key=("id",),
    )
    r_nn = TableSchema(
        name="r_nn",
        columns={
            "id": ColumnMeta("id", "INTEGER", nullable=False, is_pk=True),
            "k": ColumnMeta("k", "INTEGER", nullable=False),
            "v": ColumnMeta("v", "INTEGER", nullable=False),
        },
        primary_key=("id",),
    )
    s_nn = TableSchema(
        name="s_nn",
        columns={
            "id": ColumnMeta("id", "INTEGER", nullable=False, is_pk=True),
            "k": ColumnMeta("k", "INTEGER", nullable=False),
            "v": ColumnMeta("v", "INTEGER", nullable=False),
        },
        primary_key=("id",),
    )
    r_null = TableSchema(
        name="r_null",
        columns={
            "id": ColumnMeta("id", "INTEGER", nullable=False, is_pk=True),
            "k": ColumnMeta("k", "INTEGER", nullable=True),
            "v": ColumnMeta("v", "INTEGER", nullable=True),
        },
        primary_key=("id",),
    )
    s_null = TableSchema(
        name="s_null",
        columns={
            "id": ColumnMeta("id", "INTEGER", nullable=False, is_pk=True),
            "k": ColumnMeta("k", "INTEGER", nullable=True),
            "v": ColumnMeta("v", "INTEGER", nullable=True),
        },
        primary_key=("id",),
    )
    bag_t = TableSchema(
        name="bag_t",
        columns={
            "k": ColumnMeta("k", "INTEGER", nullable=True),
            "v": ColumnMeta("v", "INTEGER", nullable=True),
        },
    )
    return SchemaCatalog(
        tables={
            "orders": orders,
            "customers": customers,
            "lineitems": lineitems,
            "r_nn": r_nn,
            "s_nn": s_nn,
            "r_null": r_null,
            "s_null": s_null,
            "bag_t": bag_t,
        }
    )


COHORT_A_PAIRS: tuple[dict[str, Any], ...] = (
    # --- 12 Proved Equivalent Pairs ---
    {
        "id": "EQ-01",
        "category": "SC4_pk_distinct_elim",
        "expected_equivalent": True,
        "sql_a": "SELECT DISTINCT o.id, o.amount FROM orders o",
        "sql_b": "SELECT o.id, o.amount FROM orders o",
    },
    {
        "id": "EQ-02",
        "category": "SC4_distinct_idempotence",
        "expected_equivalent": True,
        "sql_a": "SELECT DISTINCT b.k FROM bag_t b",
        "sql_b": "SELECT DISTINCT sub.k FROM (SELECT DISTINCT k FROM bag_t) sub",
    },
    {
        "id": "EQ-03",
        "category": "SC3_not_in_not_exists_not_null",
        "expected_equivalent": True,
        "sql_a": "SELECT r.id FROM r_nn r WHERE r.k NOT IN (SELECT s.k FROM s_nn s)",
        "sql_b": "SELECT r.id FROM r_nn r WHERE NOT EXISTS (SELECT 1 FROM s_nn s WHERE s.k = r.k)",
    },
    {
        "id": "EQ-04",
        "category": "SC3_left_strict_where_eq_inner",
        "expected_equivalent": True,
        "sql_a": "SELECT r.id FROM r_nn r LEFT JOIN s_nn s ON r.k = s.k WHERE s.v = 5",
        "sql_b": "SELECT r.id FROM r_nn r INNER JOIN s_nn s ON r.k = s.k WHERE s.v = 5",
    },
    {
        "id": "EQ-05",
        "category": "count_star_eq_count_not_null",
        "expected_equivalent": True,
        "sql_a": "SELECT COUNT(*) FROM r_nn",
        "sql_b": "SELECT COUNT(k) FROM r_nn",
    },
    {
        "id": "EQ-06",
        "category": "SC5_exact_sum_count_avg_decomp",
        "expected_equivalent": True,
        "sql_a": "SELECT AVG(amount) FROM orders",
        "sql_b": (
            "SELECT SUM(s) * 1.0 / SUM(n) FROM "
            "(SELECT SUM(amount) AS s, COUNT(amount) AS n FROM orders GROUP BY cust_id) sub"
        ),
    },
    {
        "id": "EQ-07",
        "category": "SC2_left_preagg_grain_exact",
        "expected_equivalent": True,
        "sql_a": "SELECT SUM(o.amount) FROM orders o",
        "sql_b": (
            "SELECT SUM(o.amount) FROM orders o LEFT JOIN "
            "(SELECT order_id FROM lineitems GROUP BY order_id) li ON o.id = li.order_id"
        ),
    },
    {
        "id": "EQ-08",
        "category": "where_and_commutativity",
        "expected_equivalent": True,
        "sql_a": "SELECT o.id FROM orders o WHERE o.amount > 10 AND o.cust_id = 1",
        "sql_b": "SELECT o.id FROM orders o WHERE o.cust_id = 1 AND o.amount > 10",
    },
    {
        "id": "EQ-09",
        "category": "inner_join_commutativity",
        "expected_equivalent": True,
        "sql_a": "SELECT o.id, c.id FROM orders o INNER JOIN customers c ON o.cust_id = c.id",
        "sql_b": "SELECT o.id, c.id FROM customers c INNER JOIN orders o ON c.id = o.cust_id",
    },
    {
        "id": "EQ-10",
        "category": "3vl_tautology_elim",
        "expected_equivalent": True,
        "sql_a": "SELECT o.id FROM orders o WHERE o.amount > 5 AND 1 = 1",
        "sql_b": "SELECT o.id FROM orders o WHERE o.amount > 5",
    },
    {
        "id": "EQ-11",
        "category": "order_limit_unique_pk_tiebreaker",
        "expected_equivalent": True,
        "sql_a": "SELECT o.id, o.amount FROM orders o ORDER BY o.id ASC LIMIT 2",
        "sql_b": "SELECT o.id, o.amount FROM orders o WHERE 1 = 1 ORDER BY o.id ASC LIMIT 2",
    },
    {
        "id": "EQ-12",
        "category": "3vl_demorgan_not_or",
        "expected_equivalent": True,
        "sql_a": "SELECT r.id FROM r_nn r WHERE NOT (r.k = 1 OR r.k = 2)",
        "sql_b": "SELECT r.id FROM r_nn r WHERE r.k != 1 AND r.k != 2",
    },
    # --- 12 Non-Equivalent Trap Pairs (Live sqlite3 Counterexample Confirmed) ---
    {
        "id": "NEQ-01",
        "category": "BUG1_fanout_sum_inflation",
        "expected_equivalent": False,
        "sql_a": "SELECT SUM(o.amount) FROM orders o",
        "sql_b": "SELECT SUM(o.amount) FROM orders o INNER JOIN lineitems li ON o.id = li.order_id",
    },
    {
        "id": "NEQ-02",
        "category": "BUG2_left_join_strict_where_pushdown",
        "expected_equivalent": False,
        "sql_a": "SELECT r.id FROM r_null r LEFT JOIN s_null s ON r.k = s.k WHERE s.v = 5",
        "sql_b": "SELECT r.id FROM r_null r LEFT JOIN s_null s ON r.k = s.k AND s.v = 5",
    },
    {
        "id": "NEQ-03",
        "category": "BUG3_not_in_null_poison_vs_not_exists",
        "expected_equivalent": False,
        "sql_a": "SELECT r.id FROM r_null r WHERE r.k NOT IN (SELECT s.k FROM s_null s)",
        "sql_b": "SELECT r.id FROM r_null r WHERE NOT EXISTS (SELECT 1 FROM s_null s WHERE s.k = r.k)",
    },
    {
        "id": "NEQ-04",
        "category": "BUG4_distinct_drop_on_bag",
        "expected_equivalent": False,
        "sql_a": "SELECT DISTINCT b.k FROM bag_t b",
        "sql_b": "SELECT b.k FROM bag_t b",
    },
    {
        "id": "NEQ-05",
        "category": "BUG5_unweighted_avg_of_avg_drift",
        "expected_equivalent": False,
        "sql_a": "SELECT AVG(o.amount) FROM orders o",
        "sql_b": (
            "SELECT AVG(sub.a) FROM "
            "(SELECT AVG(amount) AS a FROM orders GROUP BY cust_id) sub"
        ),
    },
    {
        "id": "NEQ-06",
        "category": "ATK07_count_star_vs_nullable_col",
        "expected_equivalent": False,
        "sql_a": "SELECT COUNT(*) FROM r_null",
        "sql_b": "SELECT COUNT(k) FROM r_null",
    },
    {
        "id": "NEQ-07",
        "category": "ATK08_order_limit_non_unique_tiebreaker",
        "expected_equivalent": False,
        "sql_a": "SELECT b.k, b.v FROM bag_t b ORDER BY b.k ASC LIMIT 1",
        "sql_b": "SELECT b.k, b.v FROM bag_t b ORDER BY b.k ASC, b.v DESC LIMIT 1",
    },
    {
        "id": "NEQ-08",
        "category": "ATK11_null_eq_null_join_violation",
        "expected_equivalent": False,
        "sql_a": "SELECT r.id FROM r_null r INNER JOIN s_null s ON r.k = s.k",
        "sql_b": (
            "SELECT r.id FROM r_null r INNER JOIN s_null s "
            "ON r.k = s.k OR (r.k IS NULL AND s.k IS NULL)"
        ),
    },
    {
        "id": "NEQ-09",
        "category": "inner_vs_left_join_unmatched",
        "expected_equivalent": False,
        "sql_a": "SELECT r.id FROM r_null r INNER JOIN s_null s ON r.k = s.k",
        "sql_b": "SELECT r.id FROM r_null r LEFT JOIN s_null s ON r.k = s.k",
    },
    {
        "id": "NEQ-10",
        "category": "union_vs_union_all_bag",
        "expected_equivalent": False,
        "sql_a": "SELECT b.k FROM bag_t b UNION SELECT b.k FROM bag_t b",
        "sql_b": "SELECT b.k FROM bag_t b UNION ALL SELECT b.k FROM bag_t b",
    },
    {
        "id": "NEQ-11",
        "category": "3vl_self_eq_nullable_vs_true",
        "expected_equivalent": False,
        "sql_a": "SELECT r.id FROM r_null r WHERE r.k = r.k",
        "sql_b": "SELECT r.id FROM r_null r WHERE 1 = 1",
    },
    {
        "id": "NEQ-12",
        "category": "strict_gt_vs_ge_boundary",
        "expected_equivalent": False,
        "sql_a": "SELECT o.id FROM orders o WHERE o.amount > 10",
        "sql_b": "SELECT o.id FROM orders o WHERE o.amount >= 10",
    },
)


def run_cohort_a() -> dict[str, Any]:
    t0 = time.perf_counter()
    parity = verify_four_way_golden_vectors()

    schema = _build_cohort_a_schema()
    pair_results: list[dict[str, Any]] = []
    passed_pairs = 0
    cex_confirmed = 0
    cex_expected = 0

    for item in COHORT_A_PAIRS:
        pt0 = time.perf_counter()
        res = verify_equivalence(item["sql_a"], item["sql_b"], schema=schema)
        elapsed_ms = (time.perf_counter() - pt0) * 1000.0
        cert_ok, _ = verify_certificate(res.certificate)
        exp = bool(item["expected_equivalent"])
        if not exp:
            cex_expected += 1
            replay_ok = bool(
                res.counterexample is not None and res.counterexample.sqlite_replay_confirmed
            )
            if replay_ok:
                cex_confirmed += 1
            ok = (not res.equivalent) and replay_ok and cert_ok
        else:
            replay_ok = None
            ok = res.equivalent and cert_ok

        if ok:
            passed_pairs += 1
        pair_results.append(
            {
                "id": item["id"],
                "category": item["category"],
                "expected_equivalent": exp,
                "actual_equivalent": res.equivalent,
                "status": res.status,
                "cert_sha256_verified": cert_ok,
                "sqlite_counterexample_confirmed": replay_ok,
                "elapsed_ms": round(elapsed_ms, 3),
                "passed": ok,
                "reason": res.reason,
            }
        )

    total_ms = (time.perf_counter() - t0) * 1000.0
    all_passed = (
        parity.all_passed
        and passed_pairs == len(COHORT_A_PAIRS)
        and cex_confirmed == cex_expected
    )
    return {
        "cohort": "A",
        "all_passed": all_passed,
        "elapsed_ms": round(total_ms, 2),
        "four_way_parity": {
            "all_passed": parity.all_passed,
            "digest_verified": parity.digest_verified,
            "golden_vectors_sha256": parity.actual_sha256,
            "native_avx512f": parity.native_avx512f,
            "passed_vectors": parity.passed_vectors,
            "total_vectors": parity.total_vectors,
            "mismatches": [
                asdict(r) for r in parity.records if not r.matched
            ],
        },
        "sqlution_verieql_pairs": {
            "passed": passed_pairs,
            "total": len(COHORT_A_PAIRS),
            "counterexamples_confirmed_sqlite": cex_confirmed,
            "counterexamples_expected": cex_expected,
            "cases": pair_results,
        },
    }


if __name__ == "__main__":
    import json

    report = run_cohort_a()
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if report["all_passed"] else 1)
