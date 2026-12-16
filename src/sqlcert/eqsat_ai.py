"""Contextual EqSat-AI E-Graph Optimizer & Witnessed ProofDAG Engine (arXiv:2612.00698).

Carries abstract-domain facts (is_unique, not_null_cols, grain_mult_le_one,
null_preserving_where, unique_order_key) per versioned e-class and emits
canonical SHA-256 RewriteCerts referencing proved Lean 4.37.0 theorems.
"""

from __future__ import annotations

import sqlite3
from dataclasses import asdict, dataclass, field, replace
from typing import Any

from sqlcert.fanout_guard import audit_and_guard_fanout, canonical_cert_digest
from sqlcert.sql_ast import (
    BinaryExpr,
    ColumnRef,
    CompoundQuery,
    ExistsExpr,
    Expr,
    FuncExpr,
    InSubqueryExpr,
    LiteralExpr,
    SelectItem,
    SelectQuery,
    StarExpr,
    SubquerySource,
    TableSource,
    collect_aggregates,
    collect_column_refs,
    combine_conjuncts,
    parse_sql,
    split_conjuncts,
    to_sql,
)
from sqlcert.uexpr import (
    SchemaCatalog,
    is_predicate_null_preserving,
    is_predicate_strict_on_right,
)


@dataclass(frozen=True)
class AbstractFacts:
    is_unique: bool
    not_null_cols: tuple[str, ...]
    grain_mult_le_one: bool
    unique_order_key: bool


@dataclass(frozen=True)
class ProofStep:
    step_index: int
    rule_id: str
    lean_theorem: str
    eclass_before: int
    eclass_after: int
    pre_facts: dict[str, Any]
    post_facts: dict[str, Any]
    justification: str


@dataclass(frozen=True)
class RejectedRewrite:
    rule_id: str
    reason: str
    lean_theorem: str


@dataclass(frozen=True)
class RewriteCert:
    cert_type: str
    original_sql: str
    optimized_sql: str
    status: str  # OPTIMIZED | UNCHANGED_SAFE | BLOCKED_UNSAFE_PATTERN
    proof_dag: tuple[dict[str, Any], ...]
    rejected_rewrites: tuple[dict[str, Any], ...]
    final_facts: dict[str, Any]
    sha256: str = ""

    def payload_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d.pop("sha256", None)
        return d

    def with_digest(self) -> RewriteCert:
        digest = canonical_cert_digest(self.payload_dict())
        return replace(self, sha256=digest)


@dataclass(frozen=True)
class OptimizeResult:
    status: str
    original_sql: str
    optimized_sql: str
    proof_dag: tuple[ProofStep, ...] = field(default_factory=tuple)
    rejected_rewrites: tuple[RejectedRewrite, ...] = field(default_factory=tuple)
    final_facts: AbstractFacts | None = None
    certificate: RewriteCert | None = None


class VersionedEGraph:
    """Minimal versioned e-graph tracking e-class equivalences and abstract-domain facts."""

    def __init__(self) -> None:
        self._parent: dict[int, int] = {}
        self._sql_by_class: dict[int, str] = {}
        self._facts_by_class: dict[int, AbstractFacts] = {}
        self._next_id = 0

    def add(self, sql: str, facts: AbstractFacts) -> int:
        cid = self._next_id
        self._next_id += 1
        self._parent[cid] = cid
        self._sql_by_class[cid] = sql
        self._facts_by_class[cid] = facts
        return cid

    def find(self, cid: int) -> int:
        while self._parent[cid] != cid:
            self._parent[cid] = self._parent[self._parent[cid]]
            cid = self._parent[cid]
        return cid

    def union(self, a: int, b: int, merged_facts: AbstractFacts) -> int:
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self._parent[rb] = ra
        self._facts_by_class[ra] = merged_facts
        return ra


def _alias_to_table(query: SelectQuery) -> dict[str, str]:
    mapping: dict[str, str] = {}
    if isinstance(query.from_source, TableSource):
        mapping[query.from_source.ref_name] = query.from_source.name
        mapping[query.from_source.name] = query.from_source.name
    for jc in query.joins:
        if isinstance(jc.source, TableSource):
            mapping[jc.source.ref_name] = jc.source.name
            mapping[jc.source.name] = jc.source.name
    return mapping


def _resolve_col_not_null(
    ref: ColumnRef, alias_map: dict[str, str], schema: SchemaCatalog
) -> bool:
    if ref.table is not None:
        tname = alias_map.get(ref.table, ref.table)
        tschema = schema.get_table(tname)
        return tschema.is_column_not_null(ref.column) if tschema else False
    # Unqualified column: only NOT NULL if unambiguous table proves NOT NULL
    found = []
    for tname in set(alias_map.values()):
        ts = schema.get_table(tname)
        if ts and ref.column in ts.columns:
            found.append(ts.is_column_not_null(ref.column))
    return len(found) == 1 and found[0]


def _compute_initial_facts(
    query: SelectQuery, schema: SchemaCatalog, grain_safe: bool
) -> AbstractFacts:
    alias_map = _alias_to_table(query)
    not_nulls: list[str] = []
    for alias, tname in sorted(alias_map.items()):
        ts = schema.get_table(tname)
        if ts is None:
            continue
        for cname in sorted(ts.columns):
            if ts.is_column_not_null(cname):
                not_nulls.append(f"{alias}.{cname}")

    # Projection uniqueness (SC4): true iff single table (or grain-safe 1:1) projects a superkey
    is_unique = False
    if not query.joins and isinstance(query.from_source, TableSource):
        ts = schema.get_table(query.from_source.name)
        if ts is not None:
            proj_cols: set[str] = set()
            has_star = False
            for it in query.select_items:
                if isinstance(it.expr, StarExpr):
                    has_star = True
                elif isinstance(it.expr, ColumnRef):
                    proj_cols.add(it.expr.column)
            if (
                has_star and (ts.primary_key or ts.unique_keys or ts.grain_key)
            ) or ts.is_superkey(proj_cols):
                is_unique = True
    elif query.group_by:
        is_unique = True

    # ORDER BY ... LIMIT unique tie-breaker check
    unique_order = True
    if query.order_by and query.limit is not None:
        unique_order = False
        if not query.joins and isinstance(query.from_source, TableSource):
            ts = schema.get_table(query.from_source.name)
            if ts is not None:
                ob_cols = {
                    o.expr.column
                    for o in query.order_by
                    if isinstance(o.expr, ColumnRef)
                }
                if ts.is_superkey(ob_cols):
                    unique_order = True

    return AbstractFacts(
        is_unique=is_unique,
        not_null_cols=tuple(sorted(set(not_nulls))),
        grain_mult_le_one=grain_safe,
        unique_order_key=unique_order,
    )


def _detect_unweighted_avg_of_avg(query: SelectQuery) -> bool:
    """Detect AVG(sub.avg_col) over a derived subquery computing AVG(...) — BUG5 / ATK-06."""
    if not isinstance(query.from_source, SubquerySource):
        return False
    subq = query.from_source.query
    if not isinstance(subq, SelectQuery):
        return False
    sub_avg_aliases: set[str] = set()
    for it in subq.select_items:
        if isinstance(it.expr, FuncExpr) and it.expr.name == "AVG" and it.alias:
            sub_avg_aliases.add(it.alias.lower())
    if not sub_avg_aliases:
        return False
    for agg in collect_aggregates(query):
        if agg.name == "AVG" and agg.args:
            arg = agg.args[0]
            if isinstance(arg, ColumnRef) and arg.column.lower() in sub_avg_aliases:
                return True
    return False


def _rewrite_not_in_expr(
    expr: Expr,
    alias_map: dict[str, str],
    schema: SchemaCatalog,
    rejected: list[RejectedRewrite],
    applied: list[str],
) -> Expr:
    if isinstance(expr, BinaryExpr):
        return BinaryExpr(
            expr.op,
            _rewrite_not_in_expr(expr.left, alias_map, schema, rejected, applied),
            _rewrite_not_in_expr(expr.right, alias_map, schema, rejected, applied),
        )
    if isinstance(expr, InSubqueryExpr) and expr.negated:
        subq = expr.subquery
        if (
            isinstance(expr.expr, ColumnRef)
            and isinstance(subq, SelectQuery)
            and len(subq.select_items) == 1
            and isinstance(subq.select_items[0].expr, ColumnRef)
            and isinstance(subq.from_source, TableSource)
        ):
            sub_col_ref = subq.select_items[0].expr
            sub_alias_map = _alias_to_table(subq)
            probe_nn = _resolve_col_not_null(expr.expr, alias_map, schema)
            sub_nn = _resolve_col_not_null(sub_col_ref, sub_alias_map, schema)
            if probe_nn and sub_nn:
                corr_col = ColumnRef(
                    subq.from_source.ref_name, sub_col_ref.column
                )
                corr_eq = BinaryExpr("=", corr_col, expr.expr)
                new_sub_where = combine_conjuncts(
                    ([subq.where] if subq.where is not None else []) + [corr_eq]
                )
                exists_subq = SelectQuery(
                    select_items=(SelectItem(LiteralExpr(1)),),
                    from_source=subq.from_source,
                    joins=subq.joins,
                    where=new_sub_where,
                )
                applied.append(
                    f"NOT IN -> NOT EXISTS on provably NOT NULL ({expr.expr.qualified()}, {sub_col_ref.qualified()})"
                )
                return ExistsExpr(subquery=exists_subq, negated=True)
            rejected.append(
                RejectedRewrite(
                    rule_id="not_in_to_not_exists",
                    reason=(
                        f"Blocked NOT IN -> NOT EXISTS rewrite (BUG3/ATK-04): "
                        f"probe_not_null={probe_nn}, subquery_col_not_null={sub_nn}."
                    ),
                    lean_theorem="SQLCert.notIn_ind3_eq_notExists_iff_notNull",
                )
            )
    return expr


def optimize_query_eqsat_ai(
    sql: str,
    schema: SchemaCatalog | None = None,
    conn: sqlite3.Connection | None = None,
) -> OptimizeResult:
    """Run contextual EqSat-AI rewrite optimization with witnessed ProofDAG and SHA-256 cert."""
    query = parse_sql(sql)
    effective_schema = schema
    if effective_schema is None and conn is not None:
        effective_schema = SchemaCatalog.from_sqlite(conn)
    if effective_schema is None:
        effective_schema = SchemaCatalog()

    if isinstance(query, CompoundQuery):
        facts = AbstractFacts(
            is_unique=(query.op == "UNION"),
            not_null_cols=(),
            grain_mult_le_one=True,
            unique_order_key=True,
        )
        cert = RewriteCert(
            cert_type="RewriteCert",
            original_sql=sql,
            optimized_sql=to_sql(query),
            status="UNCHANGED_SAFE",
            proof_dag=(),
            rejected_rewrites=(),
            final_facts=asdict(facts),
        ).with_digest()
        return OptimizeResult(
            status="UNCHANGED_SAFE",
            original_sql=sql,
            optimized_sql=to_sql(query),
            proof_dag=(),
            rejected_rewrites=(),
            final_facts=facts,
            certificate=cert,
        )

    assert isinstance(query, SelectQuery)
    egraph = VersionedEGraph()
    proof_steps: list[ProofStep] = []
    rejected: list[RejectedRewrite] = []
    blocked_unsafe = False

    # Check grain fan-out first
    fanout_res = audit_and_guard_fanout(
        sql, schema=effective_schema, conn=conn, auto_repair=True
    )
    facts = _compute_initial_facts(
        query, effective_schema, grain_safe=not fanout_res.fanout_detected
    )
    cur_sql = to_sql(query)
    cur_class = egraph.add(cur_sql, facts)
    cur_query = query

    if fanout_res.fabricated_fd_detected:
        blocked_unsafe = True
        rejected.append(
            RejectedRewrite(
                rule_id="grain_preservation",
                reason=fanout_res.reason,
                lean_theorem="SQLCert.fanout_inflation_lower_bound_BUG1",
            )
        )
    elif fanout_res.fanout_detected and fanout_res.repaired_sql is not None:
        new_facts = AbstractFacts(
            is_unique=facts.is_unique,
            not_null_cols=facts.not_null_cols,
            grain_mult_le_one=True,
            unique_order_key=facts.unique_order_key,
        )
        next_class = egraph.add(fanout_res.repaired_sql, new_facts)
        egraph.union(cur_class, next_class, new_facts)
        proof_steps.append(
            ProofStep(
                step_index=len(proof_steps),
                rule_id="semijoin_or_preagg_fanout_repair",
                lean_theorem="SQLCert.semijoin_squash_repair_exact_SC2",
                eclass_before=cur_class,
                eclass_after=next_class,
                pre_facts=asdict(facts),
                post_facts=asdict(new_facts),
                justification=f"Repaired join fan-out via {fanout_res.repair_strategy}.",
            )
        )
        cur_class = next_class
        facts = new_facts
        repaired_parsed = parse_sql(fanout_res.repaired_sql)
        assert isinstance(repaired_parsed, SelectQuery)
        cur_query = repaired_parsed

    # Rule 0: Detect unweighted AVG(AVG_p) drift (BUG5 / ATK-06) -> fail closed
    if _detect_unweighted_avg_of_avg(cur_query):
        blocked_unsafe = True
        rejected.append(
            RejectedRewrite(
                rule_id="avg_of_avg_forbidden",
                reason="Blocked unweighted AVG(AVG_p) pattern (BUG5/ATK-06): must decompose into (SUM, COUNT).",
                lean_theorem="SQLCert.avg_of_avgs_exact_iff_SC5",
            )
        )

    # Rule 1: DISTINCT elimination iff superkey FD proved (SC4 / BUG4)
    if cur_query.distinct:
        if facts.is_unique:
            next_q = SelectQuery(
                select_items=cur_query.select_items,
                distinct=False,
                from_source=cur_query.from_source,
                joins=cur_query.joins,
                where=cur_query.where,
                group_by=cur_query.group_by,
                having=cur_query.having,
                order_by=cur_query.order_by,
                limit=cur_query.limit,
            )
            next_sql = to_sql(next_q)
            next_class = egraph.add(next_sql, facts)
            egraph.union(cur_class, next_class, facts)
            proof_steps.append(
                ProofStep(
                    step_index=len(proof_steps),
                    rule_id="drop_distinct_under_unique",
                    lean_theorem="SQLCert.distinct_elim_under_key_SC4",
                    eclass_before=cur_class,
                    eclass_after=next_class,
                    pre_facts=asdict(facts),
                    post_facts=asdict(facts),
                    justification="Projected attributes contain a superkey (r(t) <= 1); DISTINCT eliminated.",
                )
            )
            cur_query = next_q
            cur_class = next_class
        else:
            rejected.append(
                RejectedRewrite(
                    rule_id="drop_distinct_under_unique",
                    reason="Kept DISTINCT (BUG4/ATK-05): projected attributes lack a proved superkey.",
                    lean_theorem="SQLCert.distinct_drop_fails_without_key_BUG4",
                )
            )

    alias_map = _alias_to_table(cur_query)

    # Rule 2: COUNT(col) -> COUNT(*) iff col provably NOT NULL (ATK-07)
    new_items: list[SelectItem] = []
    count_rewritten = False
    for it in cur_query.select_items:
        if (
            isinstance(it.expr, FuncExpr)
            and it.expr.name == "COUNT"
            and not it.expr.distinct
            and len(it.expr.args) == 1
            and isinstance(it.expr.args[0], ColumnRef)
        ):
            cref = it.expr.args[0]
            if _resolve_col_not_null(cref, alias_map, effective_schema):
                new_items.append(
                    SelectItem(FuncExpr("COUNT", (StarExpr(None),)), alias=it.alias)
                )
                count_rewritten = True
            else:
                new_items.append(it)
                rejected.append(
                    RejectedRewrite(
                        rule_id="count_col_to_count_star",
                        reason=f"Blocked COUNT({cref.qualified()}) -> COUNT(*) (ATK-07): column is nullable.",
                        lean_theorem="SQLCert.countStar_eq_countCol_iff_notNull",
                    )
                )
        else:
            new_items.append(it)

    if count_rewritten:
        next_q = SelectQuery(
            select_items=tuple(new_items),
            distinct=cur_query.distinct,
            from_source=cur_query.from_source,
            joins=cur_query.joins,
            where=cur_query.where,
            group_by=cur_query.group_by,
            having=cur_query.having,
            order_by=cur_query.order_by,
            limit=cur_query.limit,
        )
        next_sql = to_sql(next_q)
        next_class = egraph.add(next_sql, facts)
        egraph.union(cur_class, next_class, facts)
        proof_steps.append(
            ProofStep(
                step_index=len(proof_steps),
                rule_id="count_col_to_count_star",
                lean_theorem="SQLCert.countStar_eq_countCol_iff_notNull",
                eclass_before=cur_class,
                eclass_after=next_class,
                pre_facts=asdict(facts),
                post_facts=asdict(facts),
                justification="Target column is provably NOT NULL; COUNT(col) = COUNT(*).",
            )
        )
        cur_query = next_q
        cur_class = next_class

    # Rule 3: NOT IN -> NOT EXISTS iff both sides provably NOT NULL (BUG3 / ATK-04)
    if cur_query.where is not None:
        applied_ni: list[str] = []
        new_where = _rewrite_not_in_expr(
            cur_query.where, alias_map, effective_schema, rejected, applied_ni
        )
        if applied_ni:
            next_q = SelectQuery(
                select_items=cur_query.select_items,
                distinct=cur_query.distinct,
                from_source=cur_query.from_source,
                joins=cur_query.joins,
                where=new_where,
                group_by=cur_query.group_by,
                having=cur_query.having,
                order_by=cur_query.order_by,
                limit=cur_query.limit,
            )
            next_sql = to_sql(next_q)
            next_class = egraph.add(next_sql, facts)
            egraph.union(cur_class, next_class, facts)
            proof_steps.append(
                ProofStep(
                    step_index=len(proof_steps),
                    rule_id="not_in_to_not_exists",
                    lean_theorem="SQLCert.notIn_eq_notExists_of_notNull",
                    eclass_before=cur_class,
                    eclass_after=next_class,
                    pre_facts=asdict(facts),
                    post_facts=asdict(facts),
                    justification="; ".join(applied_ni),
                )
            )
            cur_query = next_q
            cur_class = next_class

    # Rule 4: LEFT JOIN WHERE pushdown guard (SC3 / BUG2 / ATK-03)
    left_aliases = {
        jc.source.ref_name for jc in cur_query.joins if jc.join_type == "LEFT"
    }
    if left_aliases and cur_query.where is not None:
        for conj in split_conjuncts(cur_query.where):
            refs = {r.table for r in collect_column_refs(conj) if r.table is not None}
            if refs & left_aliases:
                if is_predicate_strict_on_right(conj, left_aliases):
                    rejected.append(
                        RejectedRewrite(
                            rule_id="left_join_where_pushdown",
                            reason=(
                                "Blocked LEFT JOIN WHERE-to-ON pushdown (BUG2/ATK-03): "
                                "strict right-table predicate drops unmatched NULL-padded rows."
                            ),
                            lean_theorem="SQLCert.leftJoin_strict_where_equals_inner",
                        )
                    )
                elif not is_predicate_null_preserving(conj, left_aliases):
                    rejected.append(
                        RejectedRewrite(
                            rule_id="left_join_where_pushdown",
                            reason="Blocked LEFT JOIN pushdown: predicate not provably NULL-preserving.",
                            lean_theorem="SQLCert.leftJoin_where_pushdown_SC3",
                        )
                    )

    # Rule 5: ORDER BY ... LIMIT unique tie-breaker guard (ATK-08)
    if cur_query.order_by and cur_query.limit is not None and not facts.unique_order_key:
        rejected.append(
            RejectedRewrite(
                rule_id="order_limit_tiebreaker_rewrite",
                reason="Non-unique ORDER BY ... LIMIT key (ATK-08): order-altering rewrites blocked fail-closed.",
                lean_theorem="SQLCert.order_limit_nonunique_ambiguous",
            )
        )

    final_sql = to_sql(cur_query)
    if blocked_unsafe:
        status = "BLOCKED_UNSAFE_PATTERN"
    elif proof_steps:
        status = "OPTIMIZED"
    else:
        status = "UNCHANGED_SAFE"

    cert = RewriteCert(
        cert_type="RewriteCert",
        original_sql=sql,
        optimized_sql=final_sql,
        status=status,
        proof_dag=tuple(asdict(s) for s in proof_steps),
        rejected_rewrites=tuple(asdict(r) for r in rejected),
        final_facts=asdict(facts),
    ).with_digest()

    return OptimizeResult(
        status=status,
        original_sql=sql,
        optimized_sql=final_sql,
        proof_dag=tuple(proof_steps),
        rejected_rewrites=tuple(rejected),
        final_facts=facts,
        certificate=cert,
    )
