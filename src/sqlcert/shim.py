"""Drop-In SQLCert Shim & Fail-Closed sqlite3 / DB-API Middleware.

Beats the standalone Betamax adoption trap (Law 5A1) via 1-line integration:
    conn = sqlcert.wrap_connection(sqlite3_conn, mode="block" | "repair")
and top-level helpers:
    verify_equivalence(), guard_fanout(), optimize_certified(), verify_certificate().
"""

from __future__ import annotations

import sqlite3
from dataclasses import dataclass
from typing import Any

from sqlcert.eqsat_ai import OptimizeResult, _detect_unweighted_avg_of_avg, optimize_query_eqsat_ai
from sqlcert.fanout_guard import FanoutGuardResult, audit_and_guard_fanout
from sqlcert.sql_ast import (
    BinaryExpr,
    ColumnRef,
    Expr,
    InSubqueryExpr,
    Query,
    SelectQuery,
    TableSource,
    UnaryExpr,
    parse_sql,
    split_conjuncts,
)
from sqlcert.uexpr import SchemaCatalog, is_predicate_strict_on_right
from sqlcert.verify import verify_certificate_digest
from sqlcert.z3_equiv import EquivResult, verify_sql_equivalence


class SQLCertBlockedError(RuntimeError):
    """Fail-closed error raised whenever SQLCert detects an unverified or hazardous SQL pattern."""

    def __init__(
        self,
        message: str,
        *,
        code: str,
        attack_class: str,
        certificate: Any | None = None,
    ) -> None:
        super().__init__(message)
        self.code = code
        self.attack_class = attack_class
        self.reason = message
        self.certificate = certificate


def verify_equivalence(
    sql_a: str,
    sql_b: str,
    schema: SchemaCatalog | None = None,
    conn: sqlite3.Connection | None = None,
    bound_k: int = 2,
) -> EquivResult:
    """Verify bag/3VL/order SQL equivalence with Lean theorems & Z3 SQLite counterexamples."""
    return verify_sql_equivalence(sql_a, sql_b, schema=schema, conn=conn, bound_k=bound_k)


def guard_fanout(
    sql: str,
    schema: SchemaCatalog | None = None,
    conn: sqlite3.Connection | None = None,
    auto_repair: bool = True,
    verify_live_fds: bool = True,
) -> FanoutGuardResult:
    """Detect 1-to-many / many-to-many / multi-hop join fan-out & repair via SC2 squash."""
    return audit_and_guard_fanout(
        sql,
        schema=schema,
        conn=conn,
        auto_repair=auto_repair,
        verify_live_fds=verify_live_fds,
    )


def optimize_certified(
    sql: str,
    schema: SchemaCatalog | None = None,
    conn: sqlite3.Connection | None = None,
) -> OptimizeResult:
    """Run contextual EqSat-AI optimizer emitting a SHA-256 ProofDAG RewriteCert."""
    return optimize_query_eqsat_ai(sql, schema=schema, conn=conn)


def verify_certificate(cert: Any) -> tuple[bool, str]:
    """Fail-closed SHA-256 certificate verification (ATK-09)."""
    return verify_certificate_digest(cert)


# ---------------------------------------------------------------------------
# Fail-Closed Static & Live Semantic Trap Detectors (ATK-01..ATK-12)
# ---------------------------------------------------------------------------


def _alias_table_map(query: SelectQuery) -> dict[str, str]:
    m: dict[str, str] = {}
    if isinstance(query.from_source, TableSource):
        m[query.from_source.ref_name] = query.from_source.name
        m[query.from_source.name] = query.from_source.name
    for jc in query.joins:
        if isinstance(jc.source, TableSource):
            m[jc.source.ref_name] = jc.source.name
            m[jc.source.name] = jc.source.name
    return m


def _col_is_not_null(ref: ColumnRef, amap: dict[str, str], schema: SchemaCatalog) -> bool:
    if ref.table is not None:
        tname = amap.get(ref.table, ref.table)
        ts = schema.get_table(tname)
        return ts.is_column_not_null(ref.column) if ts else False
    hits = []
    for tname in set(amap.values()):
        ts = schema.get_table(tname)
        if ts and ref.column in ts.columns:
            hits.append(ts.is_column_not_null(ref.column))
    return len(hits) == 1 and hits[0]


def _has_nullable_not_in(expr: Expr | None, amap: dict[str, str], schema: SchemaCatalog) -> bool:
    if expr is None:
        return False
    if isinstance(expr, InSubqueryExpr) and expr.negated:
        # Probe column nullable OR subquery projected column nullable -> BUG3 / ATK-04
        probe_nn = (
            isinstance(expr.expr, ColumnRef)
            and _col_is_not_null(expr.expr, amap, schema)
        )
        sub_nn = False
        subq = expr.subquery
        if (
            isinstance(subq, SelectQuery)
            and len(subq.select_items) == 1
            and isinstance(subq.select_items[0].expr, ColumnRef)
            and isinstance(subq.from_source, TableSource)
        ):
            sub_ts = schema.get_table(subq.from_source.name)
            if sub_ts is not None:
                sub_nn = sub_ts.is_column_not_null(subq.select_items[0].expr.column)
        return not (probe_nn and sub_nn)
    if isinstance(expr, BinaryExpr):
        return _has_nullable_not_in(expr.left, amap, schema) or _has_nullable_not_in(
            expr.right, amap, schema
        )
    if isinstance(expr, UnaryExpr):
        return _has_nullable_not_in(expr.operand, amap, schema)
    return False


def _expr_contains_null_eq_null_pattern(expr: Expr | None) -> bool:
    """Detect ON clauses attempting to match NULL = NULL via IS NULL AND IS NULL (ATK-11)."""
    if expr is None:
        return False
    if isinstance(expr, BinaryExpr):
        if (
            expr.op == "AND"
            and isinstance(expr.left, UnaryExpr)
            and isinstance(expr.right, UnaryExpr)
            and expr.left.op == "IS NULL"
            and expr.right.op == "IS NULL"
        ):
            return True
        return _expr_contains_null_eq_null_pattern(expr.left) or _expr_contains_null_eq_null_pattern(
            expr.right
        )
    if isinstance(expr, UnaryExpr):
        return _expr_contains_null_eq_null_pattern(expr.operand)
    return False


def _classify_inequivalence_attack(sql_a: str, sql_b: str, reason: str) -> str:
    low_a, low_b, low_r = sql_a.lower(), sql_b.lower(), reason.lower()
    if "order by" in low_r or ("order by" in low_a and "limit" in low_a):
        return "ATK-08"
    if ("left join" in low_a or "left join" in low_b) and ("where" in low_a or "where" in low_b):
        return "ATK-03"
    if "not in" in low_a or "not in" in low_b:
        return "ATK-04"
    if "distinct" in low_a or "distinct" in low_b:
        return "ATK-05"
    if "avg(" in low_a and "avg(" in low_b:
        return "ATK-06"
    if "count(*)" in low_a or "count(*)" in low_b:
        return "ATK-07"
    if "is null" in low_a or "is null" in low_b:
        return "ATK-11"
    return "ATK-01"


@dataclass(frozen=True)
class GuardExecutionRecord:
    original_sql: str
    executed_sql: str
    status: str  # VERIFIED | REPAIRED | BLOCKED
    attack_class: str | None
    reason: str
    certificate: Any | None = None


class SQLCertCursor:
    """Drop-in guarded sqlite3 cursor wrapper."""

    def __init__(self, wrapped_conn: SQLCertConnection, raw_cursor: sqlite3.Cursor) -> None:
        self._wrapped = wrapped_conn
        self._raw = raw_cursor

    def execute(self, sql: str, parameters: Any = ()) -> SQLCertCursor:
        checked_sql = self._wrapped._audit_sql_for_execution(sql)
        if parameters:
            self._raw.execute(checked_sql, parameters)
        else:
            self._raw.execute(checked_sql)
        return self

    def fetchone(self) -> Any:
        return self._raw.fetchone()

    def fetchall(self) -> list[Any]:
        return self._raw.fetchall()

    def fetchmany(self, size: int | None = None) -> list[Any]:
        return self._raw.fetchmany(size) if size is not None else self._raw.fetchmany()

    def close(self) -> None:
        self._raw.close()

    @property
    def description(self) -> Any:
        return self._raw.description

    @property
    def rowcount(self) -> int:
        return self._raw.rowcount

    def __iter__(self) -> Any:
        return iter(self._raw)


class SQLCertConnection:
    """Drop-in fail-closed sqlite3 connection middleware (wrap_connection)."""

    def __init__(
        self,
        raw_conn: sqlite3.Connection,
        *,
        schema: SchemaCatalog | None = None,
        mode: str = "block",
        verify_live_fds: bool = True,
        block_semantic_traps: bool = True,
        block_ambiguous_order_limit: bool = True,
    ) -> None:
        if mode not in ("block", "repair"):
            raise ValueError(f"Unsupported SQLCert mode={mode!r}; expected 'block' or 'repair'.")
        self._raw = raw_conn
        self._explicit_schema = schema
        self.mode = mode
        self.verify_live_fds = verify_live_fds
        self.block_semantic_traps = block_semantic_traps
        self.block_ambiguous_order_limit = block_ambiguous_order_limit
        self.audit_log: list[GuardExecutionRecord] = []

    @property
    def raw_connection(self) -> sqlite3.Connection:
        return self._raw

    @property
    def last_audit(self) -> GuardExecutionRecord | None:
        return self.audit_log[-1] if self.audit_log else None

    def _effective_schema(self) -> SchemaCatalog:
        if self._explicit_schema is not None:
            return self._explicit_schema
        return SchemaCatalog.from_sqlite(self._raw)

    def _audit_sql_for_execution(self, sql: str) -> str:
        stripped = sql.strip()
        if not stripped:
            return sql
        head = stripped.split(None, 1)[0].upper()
        if head not in ("SELECT", "("):
            return sql

        try:
            query: Query = parse_sql(sql)
        except Exception as exc:
            raise SQLCertBlockedError(
                f"SQLCert fail-closed parse rejection: {exc}",
                code="BLOCKED_PARSE_UNSUPPORTED",
                attack_class="ATK-09",
            ) from exc

        schema = self._effective_schema()

        if isinstance(query, SelectQuery) and self.block_semantic_traps:
            amap = _alias_table_map(query)

            # ATK-03 (BUG2): LEFT JOIN with strict WHERE on right-side alias
            left_aliases = {
                jc.source.ref_name for jc in query.joins if jc.join_type == "LEFT"
            }
            if left_aliases and query.where is not None:
                for conj in split_conjuncts(query.where):
                    if is_predicate_strict_on_right(conj, left_aliases):
                        msg = (
                            "BLOCKED (ATK-03 / BUG2): Strict WHERE predicate on LEFT JOIN right "
                            "table silently converts LEFT JOIN to INNER JOIN (SC3)."
                        )
                        self.audit_log.append(
                            GuardExecutionRecord(sql, "", "BLOCKED", "ATK-03", msg)
                        )
                        raise SQLCertBlockedError(
                            msg,
                            code="BLOCKED_LEFT_JOIN_STRICT_WHERE",
                            attack_class="ATK-03",
                        )

            # ATK-04 (BUG3): NOT IN subquery on nullable column
            if _has_nullable_not_in(query.where, amap, schema):
                msg = (
                    "BLOCKED (ATK-04 / BUG3): NOT IN subquery over nullable column suffers "
                    "Kleene 3VL NULL poison (use NOT EXISTS or prove NOT NULL)."
                )
                self.audit_log.append(
                    GuardExecutionRecord(sql, "", "BLOCKED", "ATK-04", msg)
                )
                raise SQLCertBlockedError(
                    msg,
                    code="BLOCKED_NULLABLE_NOT_IN",
                    attack_class="ATK-04",
                )

            # ATK-06 (BUG5): Unweighted AVG(AVG) over subquery
            if _detect_unweighted_avg_of_avg(query):
                msg = (
                    "BLOCKED (ATK-06 / BUG5): Unweighted AVG(AVG_p) suffers Simpson / "
                    "unequal-partition drift (decompose via exact SUM(s)/SUM(n), SC5)."
                )
                self.audit_log.append(
                    GuardExecutionRecord(sql, "", "BLOCKED", "ATK-06", msg)
                )
                raise SQLCertBlockedError(
                    msg,
                    code="BLOCKED_UNWEIGHTED_AVG_OF_AVG",
                    attack_class="ATK-06",
                )

            # ATK-08: Non-deterministic ORDER BY ... LIMIT without unique tie-breaker
            if (
                self.block_ambiguous_order_limit
                and query.order_by
                and query.limit is not None
                and not query.joins
                and isinstance(query.from_source, TableSource)
            ):
                ts = schema.get_table(query.from_source.name)
                ob_cols = {
                    o.expr.column
                    for o in query.order_by
                    if isinstance(o.expr, ColumnRef)
                }
                if ts is None or not ts.is_superkey(ob_cols):
                    msg = (
                        f"BLOCKED (ATK-08): ORDER BY ({','.join(sorted(ob_cols))}) LIMIT "
                        f"{query.limit} lacks a unique tie-breaker key."
                    )
                    self.audit_log.append(
                        GuardExecutionRecord(sql, "", "BLOCKED", "ATK-08", msg)
                    )
                    raise SQLCertBlockedError(
                        msg,
                        code="BLOCKED_AMBIGUOUS_ORDER_LIMIT",
                        attack_class="ATK-08",
                    )

            # ATK-11: NULL = NULL join matching pattern
            for jc in query.joins:
                if _expr_contains_null_eq_null_pattern(jc.on_expr):
                    msg = (
                        "BLOCKED (ATK-11): Join ON clause matches NULL = NULL via IS NULL "
                        "conjunction, violating SQL 3VL equi-join semantics."
                    )
                    self.audit_log.append(
                        GuardExecutionRecord(sql, "", "BLOCKED", "ATK-11", msg)
                    )
                    raise SQLCertBlockedError(
                        msg,
                        code="BLOCKED_NULL_EQ_NULL_JOIN",
                        attack_class="ATK-11",
                    )

        # Grain-Aware Fan-Out & Live FD Audit (ATK-01, ATK-02, ATK-10, ATK-12)
        fan_res = audit_and_guard_fanout(
            sql,
            schema=schema,
            conn=self._raw,
            auto_repair=(self.mode == "repair"),
            verify_live_fds=self.verify_live_fds,
        )

        if fan_res.fabricated_fd_detected:
            self.audit_log.append(
                GuardExecutionRecord(
                    sql, "", "BLOCKED", "ATK-10", fan_res.reason, fan_res.certificate
                )
            )
            raise SQLCertBlockedError(
                fan_res.reason,
                code="BLOCKED_FABRICATED_FD",
                attack_class="ATK-10",
                certificate=fan_res.certificate,
            )

        if fan_res.fanout_detected:
            risky_edges = [e for e in fan_res.edge_audits if e.is_fanout_risk]
            if len(fan_res.edge_audits) >= 2 and any(e.join_index >= 1 for e in risky_edges):
                atk = "ATK-02" if len(risky_edges) >= 2 else "ATK-12"
            elif (
                isinstance(query, SelectQuery)
                and len(query.joins) >= 2
            ):
                atk = "ATK-02"
            else:
                atk = "ATK-01"

            if self.mode == "block":
                self.audit_log.append(
                    GuardExecutionRecord(
                        sql, "", "BLOCKED", atk, fan_res.reason, fan_res.certificate
                    )
                )
                raise SQLCertBlockedError(
                    f"BLOCKED ({atk}): {fan_res.reason}",
                    code="BLOCKED_FANOUT",
                    attack_class=atk,
                    certificate=fan_res.certificate,
                )

            assert fan_res.repaired_sql is not None
            self.audit_log.append(
                GuardExecutionRecord(
                    sql,
                    fan_res.repaired_sql,
                    "REPAIRED",
                    atk,
                    f"Auto-repaired via {fan_res.repair_strategy} (SC2).",
                    fan_res.certificate,
                )
            )
            return fan_res.repaired_sql

        self.audit_log.append(
            GuardExecutionRecord(
                sql, sql, "VERIFIED", None, "Grain & 3VL semantics verified.", fan_res.certificate
            )
        )
        return sql

    def execute(self, sql: str, parameters: Any = ()) -> SQLCertCursor:
        cur = self.cursor()
        return cur.execute(sql, parameters)

    def execute_certified_rewrite(
        self,
        original_sql: str,
        candidate_sql: str,
        *,
        certificate: Any | None = None,
        parameters: Any = (),
    ) -> SQLCertCursor:
        """Verify certificate SHA-256 (ATK-09) and SQL equivalence (ATK-03..08, ATK-11) before running."""
        if certificate is not None:
            ok, msg = verify_certificate_digest(certificate)
            if not ok:
                self.audit_log.append(
                    GuardExecutionRecord(candidate_sql, "", "BLOCKED", "ATK-09", msg, certificate)
                )
                raise SQLCertBlockedError(
                    msg,
                    code="BLOCKED_TAMPERED_CERTIFICATE",
                    attack_class="ATK-09",
                    certificate=certificate,
                )

        schema = self._effective_schema()
        eq_res = verify_sql_equivalence(original_sql, candidate_sql, schema=schema, conn=self._raw)
        if not eq_res.equivalent:
            atk = _classify_inequivalence_attack(original_sql, candidate_sql, eq_res.reason)
            msg = f"BLOCKED ({atk}): Candidate rewrite is NOT equivalent — {eq_res.reason}"
            self.audit_log.append(
                GuardExecutionRecord(
                    candidate_sql, "", "BLOCKED", atk, msg, eq_res.certificate
                )
            )
            raise SQLCertBlockedError(
                msg,
                code="BLOCKED_INEQUIVALENT_REWRITE",
                attack_class=atk,
                certificate=eq_res.certificate,
            )

        return self.execute(candidate_sql, parameters)

    def cursor(self) -> SQLCertCursor:
        return SQLCertCursor(self, self._raw.cursor())

    def commit(self) -> None:
        self._raw.commit()

    def rollback(self) -> None:
        self._raw.rollback()

    def close(self) -> None:
        self._raw.close()

    def __enter__(self) -> SQLCertConnection:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()


def wrap_connection(
    conn: sqlite3.Connection,
    *,
    schema: SchemaCatalog | None = None,
    mode: str = "block",
    verify_live_fds: bool = True,
    block_semantic_traps: bool = True,
    block_ambiguous_order_limit: bool = True,
) -> SQLCertConnection:
    """Wrap an existing sqlite3.Connection with SQLCert fail-closed verification middleware."""
    return SQLCertConnection(
        conn,
        schema=schema,
        mode=mode,
        verify_live_fds=verify_live_fds,
        block_semantic_traps=block_semantic_traps,
        block_ambiguous_order_limit=block_ambiguous_order_limit,
    )
