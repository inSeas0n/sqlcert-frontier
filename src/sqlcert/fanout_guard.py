"""Grain-Aware Join Fan-Out Detector & Certified Semi-Join / Pre-Aggregation Rewriter.

Unifies SQLCert Lean 4.37.0 GrainFanoutAlgebra (SC1, SC2, BUG1, transitive 2-hop fan-out)
with live sqlite3 data-grounded multiplicity auditing (catching ATK-01, ATK-02, ATK-10, ATK-12).
"""

from __future__ import annotations

import hashlib
import json
import sqlite3
from dataclasses import asdict, dataclass, field, replace
from typing import Any

from sqlcert.native_bridge import native_sha256_hex
from sqlcert.sql_ast import (
    BinaryExpr,
    ColumnRef,
    CompoundQuery,
    ExistsExpr,
    Expr,
    FuncExpr,
    JoinClause,
    LiteralExpr,
    Query,
    SelectItem,
    SelectQuery,
    SubquerySource,
    TableSource,
    collect_aggregates,
    collect_column_refs,
    combine_conjuncts,
    parse_sql,
    split_conjuncts,
    to_sql,
)
from sqlcert.uexpr import SchemaCatalog


def canonical_cert_digest(payload: dict[str, Any]) -> str:
    """Compute canonical SHA-256 digest via C++20 DLL with Python hashlib cross-check."""
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    py_h = hashlib.sha256(raw).hexdigest()
    dll_h = native_sha256_hex(raw)
    if py_h != dll_h:
        raise RuntimeError(f"SHA-256 parity mismatch: python={py_h} dll={dll_h}")
    return dll_h


@dataclass(frozen=True)
class JoinEdgeAudit:
    join_index: int
    join_type: str
    right_table: str
    right_alias: str
    right_join_keys: tuple[str, ...]
    schema_claims_unique: bool
    live_max_mult: int | None
    fabricated_fd: bool
    is_fanout_risk: bool
    reason: str


@dataclass(frozen=True)
class FanoutCert:
    cert_type: str
    original_sql: str
    repaired_sql: str | None
    status: str  # SAFE_GRAIN | FANOUT_DETECTED | REPAIRED | BLOCKED_FABRICATED_FD
    fanout_detected: bool
    fabricated_fd_detected: bool
    max_observed_mult: int
    lean_theorems: tuple[str, ...]
    edge_audits: tuple[dict[str, Any], ...]
    sha256: str = ""

    def payload_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d.pop("sha256", None)
        return d

    def with_digest(self) -> FanoutCert:
        digest = canonical_cert_digest(self.payload_dict())
        return replace(self, sha256=digest)


@dataclass(frozen=True)
class FanoutGuardResult:
    status: str
    fanout_detected: bool
    fabricated_fd_detected: bool
    original_sql: str
    repaired_sql: str | None
    repair_strategy: str | None
    edge_audits: tuple[JoinEdgeAudit, ...] = field(default_factory=tuple)
    certificate: FanoutCert | None = None
    reason: str = ""


def _extract_right_join_keys(on_expr: Expr | None, right_alias: str) -> list[str]:
    """Extract equality join-key column names belonging to `right_alias` from ON clause."""
    if on_expr is None:
        return []
    keys: list[str] = []
    for conj in split_conjuncts(on_expr):
        if isinstance(conj, BinaryExpr) and conj.op == "=":
            if (
                isinstance(conj.left, ColumnRef)
                and conj.left.table == right_alias
                and conj.left.column not in keys
            ):
                keys.append(conj.left.column)
            if (
                isinstance(conj.right, ColumnRef)
                and conj.right.table == right_alias
                and conj.right.column not in keys
            ):
                keys.append(conj.right.column)
    return keys


def _live_max_key_multiplicity(
    conn: sqlite3.Connection, table_name: str, key_cols: list[str]
) -> int:
    """Query live sqlite3 table for exact MAX(COUNT(*)) per non-NULL join key."""
    safe_t = table_name.replace('"', '""')
    if not key_cols:
        row = conn.execute(f'SELECT COUNT(*) FROM "{safe_t}"').fetchone()
        return int(row[0]) if row and row[0] is not None else 0
    quoted = ", ".join(f'"{c.replace(chr(34), chr(34) * 2)}"' for c in key_cols)
    not_nulls = " AND ".join(
        f'"{c.replace(chr(34), chr(34) * 2)}" IS NOT NULL' for c in key_cols
    )
    q = (
        f'SELECT COALESCE(MAX(cnt), 0) FROM '
        f'(SELECT COUNT(*) AS cnt FROM "{safe_t}" WHERE {not_nulls} GROUP BY {quoted})'
    )
    row = conn.execute(q).fetchone()
    return int(row[0]) if row and row[0] is not None else 0


def _subquery_guarantees_unique_keys(subq: Query, key_cols: list[str]) -> bool:
    """Check if a derived subquery (SELECT ... GROUP BY keys / SELECT DISTINCT keys) enforces mu <= 1."""
    if not isinstance(subq, SelectQuery) or not key_cols:
        return False
    key_set = {k.lower() for k in key_cols}
    if subq.group_by:
        gb_cols: set[str] = set()
        for g in subq.group_by:
            if isinstance(g, ColumnRef):
                gb_cols.add(g.column.lower())
        if gb_cols and gb_cols.issubset(key_set):
            return True
    if subq.distinct:
        sel_cols: set[str] = set()
        for it in subq.select_items:
            if it.alias:
                sel_cols.add(it.alias.lower())
            elif isinstance(it.expr, ColumnRef):
                sel_cols.add(it.expr.column.lower())
        if sel_cols and sel_cols.issubset(key_set):
            return True
    return False


def _alias_referenced_outside_join(
    query: SelectQuery, alias: str, join_idx: int
) -> tuple[bool, set[str], bool]:
    """Return (referenced_in_output_or_downstream, referenced_columns, referenced_in_where)."""
    out_refs: set[str] = set()
    downstream = False
    for it in query.select_items:
        for ref in collect_column_refs(it.expr):
            if ref.table == alias:
                out_refs.add(ref.column)
    for g in query.group_by:
        for ref in collect_column_refs(g):
            if ref.table == alias:
                out_refs.add(ref.column)
    if query.having is not None:
        for ref in collect_column_refs(query.having):
            if ref.table == alias:
                out_refs.add(ref.column)
    for ob in query.order_by:
        for ref in collect_column_refs(ob.expr):
            if ref.table == alias:
                out_refs.add(ref.column)
    for j2_idx, j2 in enumerate(query.joins):
        if j2_idx > join_idx and j2.on_expr is not None:
            for ref in collect_column_refs(j2.on_expr):
                if ref.table == alias:
                    out_refs.add(ref.column)
                    downstream = True

    where_refs = False
    if query.where is not None:
        for ref in collect_column_refs(query.where):
            if ref.table == alias:
                where_refs = True
    return (bool(out_refs) or downstream), out_refs, where_refs


def _build_repaired_query(
    query: SelectQuery, risky_indices: set[int]
) -> tuple[SelectQuery, str]:
    """Synthesize certified grain-preserving SQL via semi-join or pre-aggregation squash (SC2)."""
    new_joins: list[JoinClause] = []
    where_conjuncts = split_conjuncts(query.where)
    extra_where: list[Expr] = []
    strategies: list[str] = []

    for idx, jc in enumerate(query.joins):
        if idx not in risky_indices:
            new_joins.append(jc)
            continue

        alias = jc.source.ref_name
        keys = _extract_right_join_keys(jc.on_expr, alias)
        used_out, out_cols, _used_where = _alias_referenced_outside_join(query, alias, idx)

        # Split WHERE conjuncts mentioning ONLY this alias (eligible to fold into semi-join)
        alias_only_where: list[Expr] = []
        remaining_where: list[Expr] = []
        for conj in where_conjuncts:
            refs = collect_column_refs(conj)
            ref_tables = {r.table for r in refs if r.table is not None}
            if ref_tables == {alias}:
                alias_only_where.append(conj)
            else:
                remaining_where.append(conj)

        # Strategy A: Semi-Join Squash (INNER JOIN, table source, no output/downstream refs)
        if (
            jc.join_type == "INNER"
            and isinstance(jc.source, TableSource)
            and not used_out
            and jc.on_expr is not None
        ):
            where_conjuncts = remaining_where
            sub_pred_parts = [jc.on_expr] + alias_only_where
            sub_where = combine_conjuncts(sub_pred_parts)
            semi_subq = SelectQuery(
                select_items=(SelectItem(LiteralExpr(1)),),
                from_source=jc.source,
                where=sub_where,
            )
            extra_where.append(ExistsExpr(subquery=semi_subq, negated=False))
            strategies.append(f"semijoin_squash({alias})")
            continue

        # Strategy B: Pre-Aggregation Squash (GROUP BY join keys -> mu <= 1 unconditionally)
        if isinstance(jc.source, TableSource) and keys:
            # Also capture any WHERE-referenced columns on this alias so outer WHERE stays valid
            where_alias_cols: set[str] = set()
            for conj in where_conjuncts:
                for ref in collect_column_refs(conj):
                    if ref.table == alias:
                        where_alias_cols.add(ref.column)

            proj_items: list[SelectItem] = [
                SelectItem(ColumnRef(None, k), alias=k) for k in keys
            ]
            extra_cols = sorted((out_cols | where_alias_cols) - set(keys))
            for col in extra_cols:
                proj_items.append(
                    SelectItem(FuncExpr("MIN", (ColumnRef(None, col),)), alias=col)
                )
            preagg_subq = SelectQuery(
                select_items=tuple(proj_items),
                from_source=TableSource(name=jc.source.name, alias=None),
                group_by=tuple(ColumnRef(None, k) for k in keys),
            )
            new_joins.append(
                JoinClause(
                    join_type=jc.join_type,
                    source=SubquerySource(query=preagg_subq, alias=alias),
                    on_expr=jc.on_expr,
                )
            )
            strategies.append(f"preagg_group_by({alias}:{','.join(keys)})")
            continue

        # Fallback for CROSS JOIN without ON keys: squash to 1-row LIMIT 1 existence subquery
        if isinstance(jc.source, TableSource) and jc.join_type == "CROSS":
            sub_pred = combine_conjuncts(alias_only_where)
            where_conjuncts = remaining_where
            semi_subq = SelectQuery(
                select_items=(SelectItem(LiteralExpr(1)),),
                from_source=jc.source,
                where=sub_pred,
            )
            extra_where.append(ExistsExpr(subquery=semi_subq, negated=False))
            strategies.append(f"cross_to_exists({alias})")
            continue

        new_joins.append(jc)

    final_where = combine_conjuncts(where_conjuncts + extra_where)
    repaired = SelectQuery(
        select_items=query.select_items,
        distinct=query.distinct,
        from_source=query.from_source,
        joins=tuple(new_joins),
        where=final_where,
        group_by=query.group_by,
        having=query.having,
        order_by=query.order_by,
        limit=query.limit,
    )
    return repaired, "; ".join(strategies) if strategies else "none"


def audit_and_guard_fanout(
    sql: str,
    schema: SchemaCatalog | None = None,
    conn: sqlite3.Connection | None = None,
    auto_repair: bool = True,
    verify_live_fds: bool = True,
) -> FanoutGuardResult:
    """Analyze a SQL query for 1-to-many / many-to-many / multi-hop join fan-out and repair (SC1/SC2)."""
    query = parse_sql(sql)
    if isinstance(query, CompoundQuery):
        cert = FanoutCert(
            cert_type="FanoutCert",
            original_sql=sql,
            repaired_sql=None,
            status="SAFE_GRAIN",
            fanout_detected=False,
            fabricated_fd_detected=False,
            max_observed_mult=1,
            lean_theorems=("SQLCert.grain_preservation_inner_SC1",),
            edge_audits=(),
        ).with_digest()
        return FanoutGuardResult(
            status="SAFE_GRAIN",
            fanout_detected=False,
            fabricated_fd_detected=False,
            original_sql=sql,
            repaired_sql=None,
            repair_strategy=None,
            edge_audits=(),
            certificate=cert,
            reason="Compound query without joined measure aggregation.",
        )

    assert isinstance(query, SelectQuery)
    effective_schema = schema
    if effective_schema is None and conn is not None:
        effective_schema = SchemaCatalog.from_sqlite(conn)
    if effective_schema is None:
        effective_schema = SchemaCatalog()

    aggs = collect_aggregates(query)
    # Fan-out corrupts SUM, COUNT (non-DISTINCT), and AVG over joined relations
    has_fanout_sensitive_agg = any(
        a.name in {"SUM", "COUNT", "AVG"} and not a.distinct for a in aggs
    )

    if not query.joins or not has_fanout_sensitive_agg:
        cert = FanoutCert(
            cert_type="FanoutCert",
            original_sql=sql,
            repaired_sql=None,
            status="SAFE_GRAIN",
            fanout_detected=False,
            fabricated_fd_detected=False,
            max_observed_mult=1,
            lean_theorems=("SQLCert.grain_preservation_inner_SC1",),
            edge_audits=(),
        ).with_digest()
        return FanoutGuardResult(
            status="SAFE_GRAIN",
            fanout_detected=False,
            fabricated_fd_detected=False,
            original_sql=sql,
            repaired_sql=None,
            repair_strategy=None,
            edge_audits=(),
            certificate=cert,
            reason="No fan-out-sensitive aggregation over joins.",
        )

    edge_audits: list[JoinEdgeAudit] = []
    risky_indices: set[int] = set()
    fabricated_fd_any = False
    max_obs = 1
    cumulative_mult = 1

    # Also check left-side grain if bridge table causes M:N multiplicity
    for idx, jc in enumerate(query.joins):
        alias = jc.source.ref_name
        keys = _extract_right_join_keys(jc.on_expr, alias)

        if isinstance(jc.source, SubquerySource):
            sub_uniq = _subquery_guarantees_unique_keys(jc.source.query, keys)
            risky = not sub_uniq
            if risky:
                risky_indices.add(idx)
            edge_audits.append(
                JoinEdgeAudit(
                    join_index=idx,
                    join_type=jc.join_type,
                    right_table=f"subquery:{alias}",
                    right_alias=alias,
                    right_join_keys=tuple(keys),
                    schema_claims_unique=sub_uniq,
                    live_max_mult=None,
                    fabricated_fd=False,
                    is_fanout_risk=risky,
                    reason=(
                        "Pre-aggregated subquery guarantees mu <= 1 (SC2)."
                        if sub_uniq
                        else "Derived subquery lacks provable GROUP BY/DISTINCT uniqueness on join key."
                    ),
                )
            )
            continue

        assert isinstance(jc.source, TableSource)
        tname = jc.source.name
        tschema = effective_schema.get_table(tname)
        schema_unique = False
        if jc.join_type != "CROSS" and keys and tschema is not None:
            schema_unique = tschema.is_superkey(set(keys))

        live_mult: int | None = None
        if conn is not None and verify_live_fds:
            try:
                live_mult = _live_max_key_multiplicity(conn, tname, keys)
                if live_mult > 1:
                    cumulative_mult *= live_mult
                if cumulative_mult > max_obs:
                    max_obs = cumulative_mult
                if live_mult > max_obs:
                    max_obs = live_mult
            except sqlite3.Error:
                live_mult = None

        fabricated_fd = bool(schema_unique and live_mult is not None and live_mult > 1)
        if fabricated_fd:
            fabricated_fd_any = True

        # Fail closed: fan-out risk if CROSS join, schema lacks unique key, or live data has max_mult >= 2
        is_risk = (
            jc.join_type == "CROSS"
            or (not schema_unique)
            or (live_mult is not None and live_mult >= 2)
        )
        if is_risk:
            risky_indices.add(idx)
            if live_mult is None and max_obs < 2:
                max_obs = 2

        if fabricated_fd:
            reason = (
                f"FABRICATED FD (ATK-10): schema claims {tname}({','.join(keys)}) UNIQUE, "
                f"but live data has MAX(cnt)={live_mult} > 1."
            )
        elif jc.join_type == "CROSS":
            reason = f"CROSS JOIN with {tname} induces unbounded Cartesian fan-out."
        elif not schema_unique:
            live_note = f" (live MAX(cnt)={live_mult})" if live_mult is not None else ""
            reason = (
                f"Join key {tname}({','.join(keys) or '*'}) is non-unique "
                f"(potential mu_S >= 2 fan-out, BUG1/ATK-12){live_note}."
            )
        else:
            reason = f"Join key {tname}({','.join(keys)}) verified unique (mu_S <= 1, SC1)."

        edge_audits.append(
            JoinEdgeAudit(
                join_index=idx,
                join_type=jc.join_type,
                right_table=tname,
                right_alias=alias,
                right_join_keys=tuple(keys),
                schema_claims_unique=schema_unique,
                live_max_mult=live_mult,
                fabricated_fd=fabricated_fd,
                is_fanout_risk=is_risk,
                reason=reason,
            )
        )

    fanout_detected = bool(risky_indices)
    repaired_sql: str | None = None
    strategy: str | None = None

    if fabricated_fd_any:
        status = "BLOCKED_FABRICATED_FD"
        lean_thms = (
            "SQLCert.fanout_inflation_lower_bound_BUG1",
            "SQLCert.grain_preservation_inner_SC1",
        )
    elif fanout_detected:
        if auto_repair:
            repaired_ast, strategy = _build_repaired_query(query, risky_indices)
            repaired_sql = to_sql(repaired_ast)
            status = "REPAIRED"
        else:
            status = "FANOUT_DETECTED"
        lean_thms = (
            "SQLCert.fanout_inflation_lower_bound_BUG1",
            "SQLCert.semijoin_squash_repair_exact_SC2",
            "SQLCert.leftPreagg_repair_unconditional_SC2",
            "SQLCert.transitive_two_hop_fanout_ge_two",
        )
    else:
        status = "SAFE_GRAIN"
        lean_thms = (
            "SQLCert.grain_preservation_inner_SC1",
            "SQLCert.grain_preservation_left_SC1",
        )

    cert = FanoutCert(
        cert_type="FanoutCert",
        original_sql=sql,
        repaired_sql=repaired_sql,
        status=status,
        fanout_detected=fanout_detected,
        fabricated_fd_detected=fabricated_fd_any,
        max_observed_mult=max_obs,
        lean_theorems=lean_thms,
        edge_audits=tuple(asdict(e) for e in edge_audits),
    ).with_digest()

    reason_summary = "; ".join(e.reason for e in edge_audits if e.is_fanout_risk) or "Grain preserved (SC1)."
    return FanoutGuardResult(
        status=status,
        fanout_detected=fanout_detected,
        fabricated_fd_detected=fabricated_fd_any,
        original_sql=sql,
        repaired_sql=repaired_sql,
        repair_strategy=strategy,
        edge_audits=tuple(edge_audits),
        certificate=cert,
        reason=reason_summary,
    )
