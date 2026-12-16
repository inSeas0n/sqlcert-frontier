"""Bag-Semiring U-Expression IR, Kleene 3VL Reference Evaluator, and Schema/Grain Metadata.

Bit-for-bit Python mirror of the Pure-Init Lean 4.37.0 specification
(UExprCore, GrainFanoutAlgebra, NullAndJoinRewrites, EqSatAIAndAggOrder, InhabitationAndRefinement).
"""

from __future__ import annotations

import sqlite3
from dataclasses import dataclass, field
from enum import IntEnum
from typing import Any

from sqlcert.sql_ast import (
    BinaryExpr,
    ColumnRef,
    CompoundQuery,
    Expr,
    FromSource,
    Query,
    SelectQuery,
    SubquerySource,
    TableSource,
    UnaryExpr,
)

# ---------------------------------------------------------------------------
# Kleene 3-Valued Logic (Bit-Exact Mirror of Lean Val3)
# ---------------------------------------------------------------------------


class Val3(IntEnum):
    FALSE = 0
    TRUE = 1
    UNKNOWN = 2


def k_not(v: Val3) -> Val3:
    if v == Val3.FALSE:
        return Val3.TRUE
    if v == Val3.TRUE:
        return Val3.FALSE
    return Val3.UNKNOWN


def k_and(a: Val3, b: Val3) -> Val3:
    if a == Val3.FALSE or b == Val3.FALSE:
        return Val3.FALSE
    if a == Val3.TRUE and b == Val3.TRUE:
        return Val3.TRUE
    return Val3.UNKNOWN


def k_or(a: Val3, b: Val3) -> Val3:
    if a == Val3.TRUE or b == Val3.TRUE:
        return Val3.TRUE
    if a == Val3.FALSE and b == Val3.FALSE:
        return Val3.FALSE
    return Val3.UNKNOWN


def ind3(v: Val3) -> int:
    return 1 if v == Val3.TRUE else 0


def eq_opt(a: int | None, b: int | None) -> Val3:
    if a is None or b is None:
        return Val3.UNKNOWN
    return Val3.TRUE if a == b else Val3.FALSE


def is_null_opt(a: Any) -> Val3:
    return Val3.TRUE if a is None else Val3.FALSE


def is_not_null_opt(a: Any) -> Val3:
    return Val3.FALSE if a is None else Val3.TRUE


def squash(n: int) -> int:
    return 0 if n == 0 else 1


def left_mult(mu: int) -> int:
    return 1 if mu == 0 else mu


# ---------------------------------------------------------------------------
# Reference Finite-Relation Evaluators (Mirroring InhabitationAndRefinement.lean)
# ---------------------------------------------------------------------------


def eval_bag_distinct(mults: list[int]) -> dict[str, Any]:
    raw_card = sum(mults)
    distinct_card = sum(squash(m) for m in mults)
    double_distinct_card = sum(squash(squash(m)) for m in mults)
    return {
        "raw_card": raw_card,
        "distinct_card": distinct_card,
        "double_distinct_card": double_distinct_card,
        "distinct_elim_exact": raw_card == distinct_card,
    }


def eval_join_fanout(
    facts: list[dict[str, Any]], dims: list[dict[str, Any]]
) -> dict[str, Any]:
    dim_mu: dict[int, int] = {}
    for d in dims:
        dk = d["join_key"]
        if dk is not None:
            dim_mu[dk] = dim_mu.get(dk, 0) + int(d["mult"])

    base_sum = 0
    inner_sum = 0
    left_sum = 0
    semi_sum = 0
    left_preagg_sum = 0
    max_mu = 0
    for f in facts:
        r = int(f["mult"])
        m = int(f["measure"])
        fk = f["join_key"]
        mu = 0 if fk is None else dim_mu.get(fk, 0)
        rm = r * m
        base_sum += rm
        inner_sum += rm * mu
        left_sum += rm * left_mult(mu)
        semi_sum += rm * squash(mu)
        left_preagg_sum += rm * left_mult(squash(mu))
        if r > 0 and mu > max_mu:
            max_mu = mu
    return {
        "base_sum": base_sum,
        "inner_join_sum": inner_sum,
        "left_join_sum": left_sum,
        "semijoin_sum": semi_sum,
        "left_preagg_sum": left_preagg_sum,
        "max_join_mult": max_mu,
        "fanout_detected": max_mu >= 2,
    }


def eval_grain_batch_python(
    fact_mults: list[int], fact_measures: list[int], join_mults: list[int]
) -> dict[str, int]:
    base_s = 0
    inner_s = 0
    left_s = 0
    semi_s = 0
    max_m = 0
    fan_rows = 0
    for r, m, mu in zip(fact_mults, fact_measures, join_mults, strict=True):
        rm = r * m
        base_s += rm
        inner_s += rm * mu
        left_s += rm * (1 if mu == 0 else mu)
        semi_s += rm * (0 if mu == 0 else 1)
        if r > 0:
            if mu > max_m:
                max_m = mu
            if mu >= 2:
                fan_rows += 1
    return {
        "base_sum": base_s,
        "inner_join_sum": inner_s,
        "left_join_sum": left_s,
        "semijoin_sum": semi_s,
        "left_preagg_sum": base_s,
        "max_join_mult": max_m,
        "fanout_rows": fan_rows,
        "fanout_detected": 1 if max_m >= 2 else 0,
    }


def eval_two_hop_fanout(
    facts: list[dict[str, Any]],
    dims1: list[dict[str, Any]],
    dims2: list[dict[str, Any]],
) -> dict[str, Any]:
    d2_mu: dict[int, int] = {}
    for d in dims2:
        k = d["join_key"]
        if k is not None:
            d2_mu[k] = d2_mu.get(k, 0) + int(d["mult"])

    h1_mu: dict[int, int] = {}
    h2_mu: dict[int, int] = {}
    for d in dims1:
        k1 = d["join_key"]
        if k1 is not None:
            dm = int(d["mult"])
            h1_mu[k1] = h1_mu.get(k1, 0) + dm
            nk = d["next_key"]
            if nk is not None:
                h2_mu[k1] = h2_mu.get(k1, 0) + dm * d2_mu.get(nk, 0)

    base_s = 0
    h1_s = 0
    h2_s = 0
    for f in facts:
        rm = int(f["mult"]) * int(f["measure"])
        base_s += rm
        fk = f["join_key"]
        if fk is not None:
            h1_s += rm * h1_mu.get(fk, 0)
            h2_s += rm * h2_mu.get(fk, 0)
    return {
        "base_sum": base_s,
        "hop1_sum": h1_s,
        "hop2_sum": h2_s,
        "fanout_detected": h2_s > base_s,
    }


def eval_left_pushdown(
    mode: int, s_vals: list[int], on_matched: bool, target: int
) -> dict[str, Any]:
    on_v = Val3.TRUE if on_matched else Val3.FALSE
    p_null = Val3.UNKNOWN if mode == 0 else Val3.TRUE
    on_matches = sum(ind3(on_v) for _ in s_vals)
    where_matched = sum(
        ind3(on_v) * ind3(Val3.TRUE if v == target else Val3.FALSE) for v in s_vals
    )
    pushed_matches = sum(
        ind3(k_and(on_v, Val3.TRUE if v == target else Val3.FALSE)) for v in s_vals
    )
    where_cnt = ind3(p_null) if on_matches == 0 else where_matched
    on_cnt = left_mult(pushed_matches)
    return {
        "where_count": where_cnt,
        "on_push_count": on_cnt,
        "pushdown_exact": where_cnt == on_cnt,
    }


def eval_not_in_vs_not_exists(
    probe: int | None, subquery_vals: list[int | None]
) -> dict[str, Any]:
    ni = Val3.TRUE
    ne = Val3.TRUE
    for y in subquery_vals:
        eq = eq_opt(probe, y)
        ni = k_and(ni, k_not(eq))
        if eq == Val3.TRUE:
            ne = Val3.FALSE
    ni_ind = ind3(ni)
    ne_ind = ind3(ne)
    return {
        "not_in_tag": int(ni),
        "not_in_ind3": ni_ind,
        "not_exists_tag": int(ne),
        "not_exists_ind3": ne_ind,
        "ind3_equal": ni_ind == ne_ind,
    }


def eval_count_star_vs_col(col_vals: list[int | None]) -> dict[str, Any]:
    cs = len(col_vals)
    cc = sum(ind3(is_not_null_opt(v)) for v in col_vals)
    return {"count_star": cs, "count_col": cc, "counts_equal": cs == cc}


def eval_avg_decomp(s1: int, n1: int, s2: int, n2: int) -> dict[str, Any]:
    lhs = 2 * n1 * n2 * (s1 + s2)
    rhs = (s1 * n2 + s2 * n1) * (n1 + n2)
    return {
        "true_cross": lhs,
        "avg_of_avg_cross": rhs,
        "avg_of_avg_exact": lhs == rhs,
    }


def eval_order_limit(rows: list[list[int]], limit: int) -> dict[str, Any]:
    pairs = [(int(r[0]), int(r[1])) for r in rows]
    sorted_pairs = sorted(pairs, key=lambda p: (p[0], p[1]))
    keys = [p[0] for p in sorted_pairs]
    unique_keys = len(keys) == len(set(keys))
    top_rows = [[p[0], p[1]] for p in sorted_pairs[:limit]]
    return {"unique_keys": unique_keys, "top_rows": top_rows}


# ---------------------------------------------------------------------------
# Schema, Integrity Constraints & Grain Metadata
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ColumnMeta:
    name: str
    col_type: str = "INTEGER"
    nullable: bool = True
    is_pk: bool = False
    is_unique: bool = False


@dataclass(frozen=True)
class ForeignKey:
    from_table: str
    from_col: str
    to_table: str
    to_col: str


@dataclass(frozen=True)
class FunctionalDependency:
    table: str
    determinant: tuple[str, ...]
    dependent: tuple[str, ...]


@dataclass(frozen=True)
class TableSchema:
    name: str
    columns: dict[str, ColumnMeta]
    primary_key: tuple[str, ...] = field(default_factory=tuple)
    unique_keys: tuple[tuple[str, ...], ...] = field(default_factory=tuple)
    grain_key: tuple[str, ...] = field(default_factory=tuple)
    fds: tuple[FunctionalDependency, ...] = field(default_factory=tuple)

    def is_column_not_null(self, col: str) -> bool:
        meta = self.columns.get(col)
        if meta is None:
            return False
        return (not meta.nullable) or meta.is_pk

    def is_superkey(self, cols: set[str]) -> bool:
        if self.primary_key and set(self.primary_key).issubset(cols):
            return True
        if self.grain_key and set(self.grain_key).issubset(cols):
            return True
        for uk in self.unique_keys:
            if uk and set(uk).issubset(cols):
                return True
        return any(meta.is_unique and cname in cols for cname, meta in self.columns.items())

    def is_key_unique(self, col: str) -> bool:
        return self.is_superkey({col})


@dataclass(frozen=True)
class SchemaCatalog:
    tables: dict[str, TableSchema] = field(default_factory=dict)
    foreign_keys: tuple[ForeignKey, ...] = field(default_factory=tuple)

    def get_table(self, name: str) -> TableSchema | None:
        if name in self.tables:
            return self.tables[name]
        low = name.lower()
        for k, v in self.tables.items():
            if k.lower() == low:
                return v
        return None

    def has_fk(self, from_table: str, from_col: str, to_table: str, to_col: str) -> bool:
        for fk in self.foreign_keys:
            if (
                fk.from_table.lower() == from_table.lower()
                and fk.from_col.lower() == from_col.lower()
                and fk.to_table.lower() == to_table.lower()
                and fk.to_col.lower() == to_col.lower()
            ):
                return True
        return False

    @classmethod
    def from_sqlite(cls, conn: sqlite3.Connection) -> SchemaCatalog:
        """Introspect tables, columns, PKs, UNIQUE indexes, and FKs from a live sqlite3 connection."""
        cur = conn.cursor()
        tbl_rows = cur.execute(
            "SELECT name FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%'"
        ).fetchall()
        tables: dict[str, TableSchema] = {}
        fks: list[ForeignKey] = []

        for (tname,) in tbl_rows:
            safe_t = tname.replace('"', '""')
            col_info = cur.execute(f'PRAGMA table_info("{safe_t}")').fetchall()
            pk_cols: list[tuple[int, str]] = []
            cols_map: dict[str, ColumnMeta] = {}
            for _cid, cname, ctype, notnull, _dflt, pk_idx in col_info:
                is_pk = pk_idx > 0
                if is_pk:
                    pk_cols.append((pk_idx, cname))
                cols_map[cname] = ColumnMeta(
                    name=cname,
                    col_type=ctype or "INTEGER",
                    nullable=not (bool(notnull) or is_pk),
                    is_pk=is_pk,
                    is_unique=False,
                )
            pk_tuple = tuple(c for _, c in sorted(pk_cols))
            if len(pk_tuple) == 1:
                only = pk_tuple[0]
                cm = cols_map[only]
                cols_map[only] = ColumnMeta(
                    name=cm.name,
                    col_type=cm.col_type,
                    nullable=False,
                    is_pk=True,
                    is_unique=True,
                )

            unique_keys: list[tuple[str, ...]] = []
            idx_list = cur.execute(f'PRAGMA index_list("{safe_t}")').fetchall()
            for idx_row in idx_list:
                idx_name = idx_row[1]
                is_unique = bool(idx_row[2])
                if is_unique:
                    safe_idx = idx_name.replace('"', '""')
                    idx_cols = tuple(
                        r[2]
                        for r in cur.execute(f'PRAGMA index_info("{safe_idx}")').fetchall()
                        if r[2] is not None
                    )
                    if idx_cols:
                        unique_keys.append(idx_cols)
                        if len(idx_cols) == 1 and idx_cols[0] in cols_map:
                            cm = cols_map[idx_cols[0]]
                            cols_map[idx_cols[0]] = ColumnMeta(
                                name=cm.name,
                                col_type=cm.col_type,
                                nullable=cm.nullable,
                                is_pk=cm.is_pk,
                                is_unique=True,
                            )

            fk_rows = cur.execute(f'PRAGMA foreign_key_list("{safe_t}")').fetchall()
            for fk_row in fk_rows:
                to_tbl = fk_row[2]
                from_c = fk_row[3]
                to_c = fk_row[4]
                if to_tbl and from_c and to_c:
                    fks.append(ForeignKey(tname, from_c, to_tbl, to_c))

            tables[tname] = TableSchema(
                name=tname,
                columns=cols_map,
                primary_key=pk_tuple,
                unique_keys=tuple(unique_keys),
                grain_key=pk_tuple,
            )

        return cls(tables=tables, foreign_keys=tuple(fks))


# ---------------------------------------------------------------------------
# Bag-Semiring U-Expression IR Nodes
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class UTable:
    name: str
    alias: str


@dataclass(frozen=True)
class USelect:
    child: UExpr
    predicate: Expr


@dataclass(frozen=True)
class UJoin:
    left: UExpr
    right: UExpr
    join_type: str  # INNER, LEFT, CROSS, SEMI
    on_expr: Expr | None


@dataclass(frozen=True)
class UDistinct:
    child: UExpr


@dataclass(frozen=True)
class UProject:
    child: UExpr
    items: tuple[str, ...]


@dataclass(frozen=True)
class UAggregate:
    child: UExpr
    group_by: tuple[str, ...]
    aggregates: tuple[str, ...]


@dataclass(frozen=True)
class UOrderLimit:
    child: UExpr
    order_keys: tuple[tuple[str, str], ...]
    limit: int | None


@dataclass(frozen=True)
class UCompound:
    op: str  # UNION, UNION ALL
    left: UExpr
    right: UExpr


UExpr = (
    UTable
    | USelect
    | UJoin
    | UDistinct
    | UProject
    | UAggregate
    | UOrderLimit
    | UCompound
)


def _source_to_uexpr(src: FromSource) -> UExpr:
    if isinstance(src, TableSource):
        return UTable(name=src.name, alias=src.ref_name)
    assert isinstance(src, SubquerySource)
    return ast_to_uexpr(src.query)


def ast_to_uexpr(query: Query) -> UExpr:
    """Compile a SQL AST into a bag-semiring U-expression IR tree."""
    if isinstance(query, CompoundQuery):
        node: UExpr = UCompound(
            op=query.op,
            left=ast_to_uexpr(query.left),
            right=ast_to_uexpr(query.right),
        )
        if query.order_by or query.limit is not None:
            node = UOrderLimit(
                child=node,
                order_keys=tuple((str(o.expr), o.direction) for o in query.order_by),
                limit=query.limit,
            )
        return node

    assert isinstance(query, SelectQuery)
    cur: UExpr = (
        _source_to_uexpr(query.from_source)
        if query.from_source is not None
        else UTable(name="__dual__", alias="__dual__")
    )
    for jc in query.joins:
        cur = UJoin(
            left=cur,
            right=_source_to_uexpr(jc.source),
            join_type=jc.join_type,
            on_expr=jc.on_expr,
        )
    if query.where is not None:
        cur = USelect(child=cur, predicate=query.where)
    if query.group_by or any(
        hasattr(item.expr, "name") and getattr(item.expr, "name", "") in {"SUM", "COUNT", "AVG", "MIN", "MAX"}
        for item in query.select_items
    ):
        cur = UAggregate(
            child=cur,
            group_by=tuple(str(g) for g in query.group_by),
            aggregates=tuple(str(it.expr) for it in query.select_items),
        )
    else:
        cur = UProject(child=cur, items=tuple(str(it.expr) for it in query.select_items))
    if query.distinct:
        cur = UDistinct(child=cur)
    if query.order_by or query.limit is not None:
        cur = UOrderLimit(
            child=cur,
            order_keys=tuple((str(o.expr), o.direction) for o in query.order_by),
            limit=query.limit,
        )
    return cur


def is_predicate_null_preserving(expr: Expr, right_aliases: set[str]) -> bool:
    """Conservatively check if `expr` evaluates to TRUE when all columns of `right_aliases` are NULL.

    Returns True ONLY when provably NULL-preserving (fails closed otherwise — SC3 / BUG2).
    """
    if isinstance(expr, UnaryExpr):
        if expr.op == "IS NULL" and isinstance(expr.operand, ColumnRef):
            return expr.operand.table in right_aliases
        return False
    if isinstance(expr, BinaryExpr):
        if expr.op == "OR":
            return is_predicate_null_preserving(
                expr.left, right_aliases
            ) or is_predicate_null_preserving(expr.right, right_aliases)
        if expr.op == "AND":
            return is_predicate_null_preserving(
                expr.left, right_aliases
            ) and is_predicate_null_preserving(expr.right, right_aliases)
        # Strict comparisons (=, !=, <, <=, >, >=) on NULL yield UNKNOWN -> FALSE!
        return False
    return False


def is_predicate_strict_on_right(expr: Expr, right_aliases: set[str]) -> bool:
    """Return True if `expr` references a right-table column in a NULL-rejecting way."""
    if isinstance(expr, UnaryExpr):
        if expr.op == "IS NOT NULL" and isinstance(expr.operand, ColumnRef):
            return expr.operand.table in right_aliases
        if expr.op == "IS NULL":
            return False
        if expr.op == "NOT":
            return is_predicate_strict_on_right(expr.operand, right_aliases)
        return False
    if isinstance(expr, BinaryExpr):
        if expr.op == "AND":
            return is_predicate_strict_on_right(
                expr.left, right_aliases
            ) or is_predicate_strict_on_right(expr.right, right_aliases)
        if expr.op == "OR":
            if is_predicate_null_preserving(expr, right_aliases):
                return False
            return is_predicate_strict_on_right(
                expr.left, right_aliases
            ) and is_predicate_strict_on_right(expr.right, right_aliases)
        if expr.op in ("=", "!=", "<", "<=", ">", ">="):
            refs_r = False
            for side in (expr.left, expr.right):
                if isinstance(side, ColumnRef) and side.table in right_aliases:
                    refs_r = True
            return refs_r
    return False
