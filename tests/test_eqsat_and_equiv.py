"""Contextual EqSat-AI Optimizer & 24-Pair SQLution/VeriEQL Equivalence Suite Tests."""

from __future__ import annotations

from bench.cohort_a_equiv_and_parity import run_cohort_a
from sqlcert.shim import optimize_certified, verify_certificate
from sqlcert.uexpr import ColumnMeta, SchemaCatalog, TableSchema


def _sample_schema() -> SchemaCatalog:
    return SchemaCatalog(
        tables={
            "orders": TableSchema(
                name="orders",
                columns={
                    "id": ColumnMeta("id", "INTEGER", nullable=False, is_pk=True),
                    "cust_id": ColumnMeta("cust_id", "INTEGER", nullable=False),
                    "amount": ColumnMeta("amount", "INTEGER", nullable=False),
                },
                primary_key=("id",),
            ),
            "r_nn": TableSchema(
                name="r_nn",
                columns={
                    "id": ColumnMeta("id", "INTEGER", nullable=False, is_pk=True),
                    "k": ColumnMeta("k", "INTEGER", nullable=False),
                },
                primary_key=("id",),
            ),
            "s_nn": TableSchema(
                name="s_nn",
                columns={
                    "id": ColumnMeta("id", "INTEGER", nullable=False, is_pk=True),
                    "k": ColumnMeta("k", "INTEGER", nullable=False),
                },
                primary_key=("id",),
            ),
            "r_null": TableSchema(
                name="r_null",
                columns={
                    "id": ColumnMeta("id", "INTEGER", nullable=False, is_pk=True),
                    "k": ColumnMeta("k", "INTEGER", nullable=True),
                    "v": ColumnMeta("v", "INTEGER", nullable=True),
                },
                primary_key=("id",),
            ),
            "s_null": TableSchema(
                name="s_null",
                columns={
                    "id": ColumnMeta("id", "INTEGER", nullable=False, is_pk=True),
                    "k": ColumnMeta("k", "INTEGER", nullable=True),
                    "v": ColumnMeta("v", "INTEGER", nullable=True),
                },
                primary_key=("id",),
            ),
            "bag_t": TableSchema(
                name="bag_t",
                columns={"k": ColumnMeta("k", "INTEGER", nullable=True)},
            ),
        }
    )


def test_eqsat_ai_drops_distinct_under_pk_and_rejects_on_bag() -> None:
    schema = _sample_schema()

    ok_res = optimize_certified("SELECT DISTINCT o.id, o.amount FROM orders o", schema=schema)
    assert ok_res.status == "OPTIMIZED"
    assert "DISTINCT" not in ok_res.optimized_sql.upper()
    assert any(s.rule_id == "drop_distinct_under_unique" for s in ok_res.proof_dag)
    assert verify_certificate(ok_res.certificate)[0] is True

    bag_res = optimize_certified("SELECT DISTINCT b.k FROM bag_t b", schema=schema)
    assert "DISTINCT" in bag_res.optimized_sql.upper()
    assert any(r.rule_id == "drop_distinct_under_unique" for r in bag_res.rejected_rewrites)
    assert verify_certificate(bag_res.certificate)[0] is True


def test_eqsat_ai_not_in_rewrite_requires_not_null() -> None:
    schema = _sample_schema()

    nn_res = optimize_certified(
        "SELECT r.id FROM r_nn r WHERE r.k NOT IN (SELECT s.k FROM s_nn s)",
        schema=schema,
    )
    assert "NOT EXISTS" in nn_res.optimized_sql.upper()
    assert any(s.rule_id == "not_in_to_not_exists" for s in nn_res.proof_dag)
    assert verify_certificate(nn_res.certificate)[0] is True

    null_res = optimize_certified(
        "SELECT r.id FROM r_null r WHERE r.k NOT IN (SELECT s.k FROM s_null s)",
        schema=schema,
    )
    assert "NOT IN" in null_res.optimized_sql.upper()
    assert any(r.rule_id == "not_in_to_not_exists" for r in null_res.rejected_rewrites)


def test_eqsat_ai_blocks_unweighted_avg_of_avg() -> None:
    schema = _sample_schema()
    res = optimize_certified(
        "SELECT AVG(sub.a) FROM (SELECT AVG(amount) AS a FROM orders GROUP BY cust_id) sub",
        schema=schema,
    )
    assert res.status == "BLOCKED_UNSAFE_PATTERN"
    assert any(r.rule_id == "avg_of_avg_forbidden" for r in res.rejected_rewrites)
    assert verify_certificate(res.certificate)[0] is True


def test_cohort_a_all_24_sqlution_verieql_pairs() -> None:
    rep = run_cohort_a()
    assert rep["all_passed"] is True
    assert rep["four_way_parity"]["passed_vectors"] == 35
    assert rep["sqlution_verieql_pairs"]["passed"] == 24
    assert rep["sqlution_verieql_pairs"]["counterexamples_confirmed_sqlite"] == 12
