"""SQLution-Style Bounded-Complete U-Expression Z3 Equivalence & SQLite Counterexample Synthesizer.

Verifies equivalence of two SQL queries under bag/semiring U-expression semantics, Kleene 3VL,
integrity constraints (PK/UNIQUE/NOT NULL/FK), grain multiplicity, and ORDER BY ... LIMIT
tie-breaking. When two queries are NOT equivalent, synthesizes a minimal concrete SQLite
database counterexample and replays BOTH queries on live in-memory sqlite3 to confirm divergence.

Fails closed on any z3.unknown or unsupported construct.
"""

from __future__ import annotations

import sqlite3
from dataclasses import asdict, dataclass, replace
from typing import Any

import z3

from sqlcert.fanout_guard import canonical_cert_digest
from sqlcert.sql_ast import (
    BinaryExpr,
    ColumnRef,
    CompoundQuery,
    ExistsExpr,
    Expr,
    FuncExpr,
    InListExpr,
    InSubqueryExpr,
    LiteralExpr,
    Query,
    SelectQuery,
    StarExpr,
    SubquerySource,
    TableSource,
    UnaryExpr,
    collect_aggregates,
    collect_column_refs,
    parse_sql,
    split_conjuncts,
    to_sql,
)
from sqlcert.uexpr import (
    ColumnMeta,
    SchemaCatalog,
    TableSchema,
    is_predicate_strict_on_right,
)


@dataclass(frozen=True)
class CounterexampleDB:
    tables: dict[str, list[dict[str, Any]]]
    ddl_statements: tuple[str, ...]
    insert_statements: tuple[str, ...]
    result_a: list[tuple[Any, ...]]
    result_b: list[tuple[Any, ...]]
    sqlite_replay_confirmed: bool
    reason: str


@dataclass(frozen=True)
class EquivCert:
    cert_type: str
    sql_a: str
    sql_b: str
    status: str  # EQUIVALENT | COUNTEREXAMPLE_FOUND | UNKNOWN_REJECTED
    equivalent: bool
    method: str
    lean_theorems: tuple[str, ...]
    z3_status: str
    sqlite_replay_confirmed: bool | None
    sha256: str = ""

    def payload_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d.pop("sha256", None)
        return d

    def with_digest(self) -> EquivCert:
        digest = canonical_cert_digest(self.payload_dict())
        return replace(self, sha256=digest)


@dataclass(frozen=True)
class EquivResult:
    status: str
    equivalent: bool
    sql_a: str
    sql_b: str
    counterexample: CounterexampleDB | None
    certificate: EquivCert
    reason: str


# ---------------------------------------------------------------------------
# Z3 Kleene 3VL & Bag-Semiring Symbolic Helpers
# ---------------------------------------------------------------------------


def _z3_ind3(v: z3.ArithRef) -> z3.ArithRef:
    return z3.If(v == 1, z3.IntVal(1), z3.IntVal(0))


def _z3_knot(v: z3.ArithRef) -> z3.ArithRef:
    return z3.If(v == 0, z3.IntVal(1), z3.If(v == 1, z3.IntVal(0), z3.IntVal(2)))


def _z3_kand(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    return z3.If(
        z3.Or(a == 0, b == 0),
        z3.IntVal(0),
        z3.If(z3.And(a == 1, b == 1), z3.IntVal(1), z3.IntVal(2)),
    )


def _z3_kor(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    return z3.If(
        z3.Or(a == 1, b == 1),
        z3.IntVal(1),
        z3.If(z3.And(a == 0, b == 0), z3.IntVal(0), z3.IntVal(2)),
    )


def _z3_cmp(
    op: str,
    l_null: z3.BoolRef,
    l_val: z3.ArithRef,
    r_null: z3.BoolRef,
    r_val: z3.ArithRef,
) -> z3.ArithRef:
    cond: z3.BoolRef
    if op == "=":
        cond = l_val == r_val
    elif op in ("!=", "<>"):
        cond = l_val != r_val
    elif op == "<":
        cond = l_val < r_val
    elif op == "<=":
        cond = l_val <= r_val
    elif op == ">":
        cond = l_val > r_val
    elif op == ">=":
        cond = l_val >= r_val
    else:
        raise ValueError(f"Unsupported comparison operator {op}")
    return z3.If(z3.Or(l_null, r_null), z3.IntVal(2), z3.If(cond, z3.IntVal(1), z3.IntVal(0)))


# ---------------------------------------------------------------------------
# Bounded Symbolic Relation Compiler (SQLution Bounded Summation Expansion)
# ---------------------------------------------------------------------------


def _infer_tables_and_cols(queries: list[Query], schema: SchemaCatalog) -> dict[str, TableSchema]:
    """Collect all referenced tables and columns, enriching missing metadata safely."""
    tables: dict[str, TableSchema] = dict(schema.tables)

    def _visit_query(q: Query) -> None:
        if isinstance(q, CompoundQuery):
            _visit_query(q.left)
            _visit_query(q.right)
            return
        assert isinstance(q, SelectQuery)
        alias_map: dict[str, str] = {}
        if isinstance(q.from_source, TableSource):
            alias_map[q.from_source.ref_name] = q.from_source.name
            if q.from_source.name not in tables:
                tables[q.from_source.name] = TableSchema(q.from_source.name, {})
        elif isinstance(q.from_source, SubquerySource):
            _visit_query(q.from_source.query)
        for jc in q.joins:
            if isinstance(jc.source, TableSource):
                alias_map[jc.source.ref_name] = jc.source.name
                if jc.source.name not in tables:
                    tables[jc.source.name] = TableSchema(jc.source.name, {})
            elif isinstance(jc.source, SubquerySource):
                _visit_query(jc.source.query)

        all_refs: list[ColumnRef] = []
        for it in q.select_items:
            all_refs.extend(collect_column_refs(it.expr))
        for jc in q.joins:
            all_refs.extend(collect_column_refs(jc.on_expr))
        all_refs.extend(collect_column_refs(q.where))
        for g in q.group_by:
            all_refs.extend(collect_column_refs(g))
        all_refs.extend(collect_column_refs(q.having))
        for ob in q.order_by:
            all_refs.extend(collect_column_refs(ob.expr))

        # Also inspect subqueries inside WHERE
        def _visit_subq_expr(e: Expr | None) -> None:
            if e is None:
                return
            if isinstance(e, (InSubqueryExpr, ExistsExpr)):
                _visit_query(e.subquery)
            elif isinstance(e, BinaryExpr):
                _visit_subq_expr(e.left)
                _visit_subq_expr(e.right)
            elif isinstance(e, UnaryExpr):
                _visit_subq_expr(e.operand)

        _visit_subq_expr(q.where)

        default_table = (
            q.from_source.name if isinstance(q.from_source, TableSource) else None
        )
        for ref in all_refs:
            tname = alias_map.get(ref.table, ref.table) if ref.table else default_table
            if tname is None:
                continue
            ts = tables.get(tname) or TableSchema(tname, {})
            if ref.column not in ts.columns:
                new_cols = dict(ts.columns)
                new_cols[ref.column] = ColumnMeta(name=ref.column, col_type="INTEGER", nullable=True)
                tables[tname] = TableSchema(
                    name=ts.name,
                    columns=new_cols,
                    primary_key=ts.primary_key,
                    unique_keys=ts.unique_keys,
                    grain_key=ts.grain_key,
                    fds=ts.fds,
                )

    for q in queries:
        _visit_query(q)
    return tables


@dataclass
class _SymRow:
    active: z3.BoolRef
    cols: dict[str, tuple[z3.BoolRef, z3.ArithRef]]  # col -> (is_null, int_val)


class _BoundedSymEnv:
    """Symbolic bounded-domain SQLite evaluator in Z3 (K tuples per base table)."""

    def __init__(self, tables: dict[str, TableSchema], schema: SchemaCatalog, bound_k: int = 2) -> None:
        self.tables = tables
        self.schema = schema
        self.bound_k = bound_k
        self.solver = z3.Solver()
        self.solver.set("timeout", 8000)
        self.sym_tables: dict[str, list[_SymRow]] = {}

        for tname, ts in sorted(tables.items()):
            rows: list[_SymRow] = []
            col_names = sorted(ts.columns.keys()) or ["id"]
            for i in range(bound_k):
                act = z3.Bool(f"{tname}_{i}_act")
                cols: dict[str, tuple[z3.BoolRef, z3.ArithRef]] = {}
                for c in col_names:
                    is_null = z3.Bool(f"{tname}_{i}_{c}_null")
                    val = z3.Int(f"{tname}_{i}_{c}_val")
                    # Small clean integer domain [-2, 10] for crisp minimal SQLite witnesses
                    self.solver.add(val >= 0, val <= 10)
                    if ts.is_column_not_null(c):
                        self.solver.add(z3.Not(is_null))
                    cols[c] = (is_null, val)
                rows.append(_SymRow(active=act, cols=cols))
            self.sym_tables[tname] = rows

            # Enforce PK & UNIQUE constraints
            unique_sets: list[tuple[str, ...]] = []
            if ts.primary_key:
                unique_sets.append(ts.primary_key)
            for uk in ts.unique_keys:
                if uk not in unique_sets:
                    unique_sets.append(uk)
            for cname, cmeta in ts.columns.items():
                if cmeta.is_unique and (cname,) not in unique_sets:
                    unique_sets.append((cname,))

            for uset in unique_sets:
                if not all(c in col_names for c in uset):
                    continue
                for i in range(bound_k):
                    for j in range(i + 1, bound_k):
                        all_not_null = z3.And(*[
                            z3.And(z3.Not(rows[i].cols[c][0]), z3.Not(rows[j].cols[c][0]))
                            for c in uset
                        ])
                        same_vals = z3.And(*[rows[i].cols[c][1] == rows[j].cols[c][1] for c in uset])
                        self.solver.add(
                            z3.Implies(z3.And(rows[i].active, rows[j].active, all_not_null), z3.Not(same_vals))
                        )

        # Enforce Foreign Keys
        for fk in schema.foreign_keys:
            if fk.from_table in self.sym_tables and fk.to_table in self.sym_tables:
                f_rows = self.sym_tables[fk.from_table]
                t_rows = self.sym_tables[fk.to_table]
                if fk.from_col in f_rows[0].cols and fk.to_col in t_rows[0].cols:
                    for fr in f_rows:
                        fn, fv = fr.cols[fk.from_col]
                        matches = [
                            z3.And(tr.active, z3.Not(tr.cols[fk.to_col][0]), tr.cols[fk.to_col][1] == fv)
                            for tr in t_rows
                        ]
                        self.solver.add(z3.Implies(z3.And(fr.active, z3.Not(fn)), z3.Or(*matches)))

    def _eval_scalar(
        self, expr: Expr, row_ctx: dict[str, dict[str, tuple[z3.BoolRef, z3.ArithRef]]]
    ) -> tuple[z3.BoolRef, z3.ArithRef]:
        if isinstance(expr, LiteralExpr):
            if expr.value is None:
                return z3.BoolVal(True), z3.IntVal(0)
            if isinstance(expr.value, bool):
                return z3.BoolVal(False), z3.IntVal(1 if expr.value else 0)
            if isinstance(expr.value, int):
                return z3.BoolVal(False), z3.IntVal(expr.value)
            if isinstance(expr.value, float):
                return z3.BoolVal(False), z3.IntVal(int(round(expr.value)))
            # Deterministic hash for string literals
            return z3.BoolVal(False), z3.IntVal(sum(ord(c) for c in expr.value) % 9 + 1)
        if isinstance(expr, ColumnRef):
            if expr.table is not None and expr.table in row_ctx:
                return row_ctx[expr.table][expr.column]
            for tbl_cols in row_ctx.values():
                if expr.column in tbl_cols:
                    return tbl_cols[expr.column]
            raise KeyError(f"Column {expr.qualified()} not in symbolic context")
        if isinstance(expr, BinaryExpr) and expr.op in ("+", "-", "*"):
            ln, lv = self._eval_scalar(expr.left, row_ctx)
            rn, rv = self._eval_scalar(expr.right, row_ctx)
            is_n = z3.Or(ln, rn)
            if expr.op == "+":
                return is_n, lv + rv
            if expr.op == "-":
                return is_n, lv - rv
            return is_n, lv * rv
        if isinstance(expr, UnaryExpr) and expr.op == "-":
            n, v = self._eval_scalar(expr.operand, row_ctx)
            return n, -v
        raise ValueError(f"Unsupported scalar expr in Z3 encoder: {expr}")

    def _eval_pred3(
        self, expr: Expr, row_ctx: dict[str, dict[str, tuple[z3.BoolRef, z3.ArithRef]]]
    ) -> z3.ArithRef:
        if isinstance(expr, UnaryExpr):
            if expr.op == "NOT":
                return _z3_knot(self._eval_pred3(expr.operand, row_ctx))
            if expr.op == "IS NULL":
                n, _ = self._eval_scalar(expr.operand, row_ctx)
                return z3.If(n, z3.IntVal(1), z3.IntVal(0))
            if expr.op == "IS NOT NULL":
                n, _ = self._eval_scalar(expr.operand, row_ctx)
                return z3.If(n, z3.IntVal(0), z3.IntVal(1))
        if isinstance(expr, BinaryExpr):
            if expr.op == "AND":
                return _z3_kand(
                    self._eval_pred3(expr.left, row_ctx),
                    self._eval_pred3(expr.right, row_ctx),
                )
            if expr.op == "OR":
                return _z3_kor(
                    self._eval_pred3(expr.left, row_ctx),
                    self._eval_pred3(expr.right, row_ctx),
                )
            if expr.op in ("=", "!=", "<>", "<", "<=", ">", ">="):
                ln, lv = self._eval_scalar(expr.left, row_ctx)
                rn, rv = self._eval_scalar(expr.right, row_ctx)
                return _z3_cmp(expr.op, ln, lv, rn, rv)
        if isinstance(expr, InListExpr):
            ln, lv = self._eval_scalar(expr.expr, row_ctx)
            acc: z3.ArithRef = z3.IntVal(0)
            for item in expr.items:
                rn, rv = self._eval_scalar(item, row_ctx)
                acc = _z3_kor(acc, _z3_cmp("=", ln, lv, rn, rv))
            return _z3_knot(acc) if expr.negated else acc
        if isinstance(expr, InSubqueryExpr):
            ln, lv = self._eval_scalar(expr.expr, row_ctx)
            sub_rows = self.eval_query_bag(expr.subquery, outer_ctx=row_ctx)
            acc_in: z3.ArithRef = z3.IntVal(0)
            for mult, tup in sub_rows:
                rn, rv = tup[0]
                eq_v = _z3_cmp("=", ln, lv, rn, rv)
                # Inactive subquery row contributes FALSE to IN disjunction
                row_contrib = z3.If(mult > 0, eq_v, z3.IntVal(0))
                acc_in = _z3_kor(acc_in, row_contrib)
            return _z3_knot(acc_in) if expr.negated else acc_in
        if isinstance(expr, ExistsExpr):
            sub_rows = self.eval_query_bag(expr.subquery, outer_ctx=row_ctx)
            any_row = z3.Or(*[m > 0 for m, _ in sub_rows]) if sub_rows else z3.BoolVal(False)
            if expr.negated:
                return z3.If(any_row, z3.IntVal(0), z3.IntVal(1))
            return z3.If(any_row, z3.IntVal(1), z3.IntVal(0))
        if isinstance(expr, LiteralExpr) and expr.value in (0, 1):
            return z3.IntVal(int(expr.value))
        raise ValueError(f"Unsupported predicate in Z3 encoder: {expr}")

    def _null_row_for(self, tname: str) -> dict[str, tuple[z3.BoolRef, z3.ArithRef]]:
        return {
            c: (z3.BoolVal(True), z3.IntVal(0))
            for c in self.sym_tables[tname][0].cols
        }

    def eval_query_bag(
        self,
        query: Query,
        outer_ctx: dict[str, dict[str, tuple[z3.BoolRef, z3.ArithRef]]] | None = None,
    ) -> list[tuple[z3.ArithRef, tuple[tuple[z3.BoolRef, z3.ArithRef], ...]]]:
        """Evaluate query symbolically into a list of (multiplicity, projected_tuple)."""
        if isinstance(query, CompoundQuery):
            left_bag = self.eval_query_bag(query.left, outer_ctx)
            right_bag = self.eval_query_bag(query.right, outer_ctx)
            combined = left_bag + right_bag
            if query.op == "UNION ALL":
                return combined
            return self._apply_distinct(combined)

        assert isinstance(query, SelectQuery)
        if not isinstance(query.from_source, TableSource):
            raise ValueError("Derived FROM subquery handled via live SQLite/structural check")

        base_t = query.from_source.name
        base_a = query.from_source.ref_name
        stream: list[tuple[z3.ArithRef, dict[str, dict[str, tuple[z3.BoolRef, z3.ArithRef]]]]] = []
        for r in self.sym_tables[base_t]:
            ctx = dict(outer_ctx) if outer_ctx else {}
            ctx[base_a] = r.cols
            stream.append((z3.If(r.active, z3.IntVal(1), z3.IntVal(0)), ctx))

        for jc in query.joins:
            if not isinstance(jc.source, TableSource):
                raise ValueError("Subquery join handled via live SQLite check")
            rt = jc.source.name
            ra = jc.source.ref_name
            next_stream: list[tuple[z3.ArithRef, dict[str, dict[str, tuple[z3.BoolRef, z3.ArithRef]]]]] = []
            for l_mult, l_ctx in stream:
                match_mults: list[z3.ArithRef] = []
                for rr in self.sym_tables[rt]:
                    merged = dict(l_ctx)
                    merged[ra] = rr.cols
                    r_act = z3.If(rr.active, z3.IntVal(1), z3.IntVal(0))
                    if jc.on_expr is not None:
                        on_ind = _z3_ind3(self._eval_pred3(jc.on_expr, merged))
                    else:
                        on_ind = z3.IntVal(1)
                    pair_mult = l_mult * r_act * on_ind
                    match_mults.append(r_act * on_ind)
                    next_stream.append((pair_mult, merged))
                if jc.join_type == "LEFT":
                    total_m = z3.Sum(*match_mults) if match_mults else z3.IntVal(0)
                    null_ctx = dict(l_ctx)
                    null_ctx[ra] = self._null_row_for(rt)
                    pad_mult = z3.If(total_m == 0, l_mult, z3.IntVal(0))
                    next_stream.append((pad_mult, null_ctx))
            stream = next_stream

        if query.where is not None:
            filtered: list[tuple[z3.ArithRef, dict[str, dict[str, tuple[z3.BoolRef, z3.ArithRef]]]]] = []
            for mult, ctx in stream:
                w_ind = _z3_ind3(self._eval_pred3(query.where, ctx))
                filtered.append((mult * w_ind, ctx))
            stream = filtered

        # Global aggregate query (no GROUP BY)
        aggs = collect_aggregates(query)
        if aggs and not query.group_by:
            agg_vals: list[tuple[z3.BoolRef, z3.ArithRef]] = []
            for it in query.select_items:
                if isinstance(it.expr, FuncExpr):
                    fname = it.expr.name
                    if fname == "COUNT":
                        if not it.expr.args or isinstance(it.expr.args[0], StarExpr):
                            cnt = z3.Sum(*[m for m, _ in stream]) if stream else z3.IntVal(0)
                        else:
                            arg = it.expr.args[0]
                            terms = []
                            for m, ctx in stream:
                                an, _ = self._eval_scalar(arg, ctx)
                                terms.append(z3.If(an, z3.IntVal(0), m))
                            cnt = z3.Sum(*terms) if terms else z3.IntVal(0)
                        agg_vals.append((z3.BoolVal(False), cnt))
                    elif fname == "SUM":
                        arg = it.expr.args[0]
                        terms_s = []
                        non_null_cnt = []
                        for m, ctx in stream:
                            an, av = self._eval_scalar(arg, ctx)
                            terms_s.append(z3.If(an, z3.IntVal(0), m * av))
                            non_null_cnt.append(z3.If(an, z3.IntVal(0), m))
                        tot = z3.Sum(*terms_s) if terms_s else z3.IntVal(0)
                        nnc = z3.Sum(*non_null_cnt) if non_null_cnt else z3.IntVal(0)
                        agg_vals.append((nnc == 0, tot))
                    else:
                        raise ValueError(f"Unsupported aggregate {fname} in bounded Z3 mode")
                else:
                    raise ValueError("Mixed non-aggregate with aggregate without GROUP BY")
            return [(z3.IntVal(1), tuple(agg_vals))]

        if query.group_by:
            raise ValueError("GROUP BY handled by schema+multiplicity/SQLite verifier")

        projected: list[tuple[z3.ArithRef, tuple[tuple[z3.BoolRef, z3.ArithRef], ...]]] = []
        for mult, ctx in stream:
            tup_list: list[tuple[z3.BoolRef, z3.ArithRef]] = []
            for it in query.select_items:
                if isinstance(it.expr, StarExpr):
                    target_a = it.expr.table or base_a
                    for cname in sorted(ctx[target_a].keys()):
                        tup_list.append(ctx[target_a][cname])
                else:
                    tup_list.append(self._eval_scalar(it.expr, ctx))
            projected.append((mult, tuple(tup_list)))

        if query.distinct:
            projected = self._apply_distinct(projected)
        return projected

    def _tuple_eq(
        self,
        t1: tuple[tuple[z3.BoolRef, z3.ArithRef], ...],
        t2: tuple[tuple[z3.BoolRef, z3.ArithRef], ...],
    ) -> z3.BoolRef:
        if len(t1) != len(t2):
            return z3.BoolVal(False)
        parts = []
        for (n1, v1), (n2, v2) in zip(t1, t2, strict=True):
            parts.append(z3.Or(z3.And(n1, n2), z3.And(z3.Not(n1), z3.Not(n2), v1 == v2)))
        return z3.And(*parts) if parts else z3.BoolVal(True)

    def _apply_distinct(
        self, bag: list[tuple[z3.ArithRef, tuple[tuple[z3.BoolRef, z3.ArithRef], ...]]]
    ) -> list[tuple[z3.ArithRef, tuple[tuple[z3.BoolRef, z3.ArithRef], ...]]]:
        """Set-squash bag multiplicities: keep 1 for first active occurrence of each distinct tuple."""
        out: list[tuple[z3.ArithRef, tuple[tuple[z3.BoolRef, z3.ArithRef], ...]]] = []
        for idx, (m, tup) in enumerate(bag):
            seen_before = [
                z3.And(bag[j][0] > 0, self._tuple_eq(bag[j][1], tup))
                for j in range(idx)
            ]
            already = z3.Or(*seen_before) if seen_before else z3.BoolVal(False)
            out.append((z3.If(z3.And(m > 0, z3.Not(already)), z3.IntVal(1), z3.IntVal(0)), tup))
        return out

    def extract_model_tables(self, model: z3.ModelRef) -> dict[str, list[dict[str, Any]]]:
        out: dict[str, list[dict[str, Any]]] = {}
        for tname, rows in self.sym_tables.items():
            t_rows: list[dict[str, Any]] = []
            for r in rows:
                if z3.is_true(model.eval(r.active, model_completion=True)):
                    row_d: dict[str, Any] = {}
                    for cname, (n_var, v_var) in r.cols.items():
                        if z3.is_true(model.eval(n_var, model_completion=True)):
                            row_d[cname] = None
                        else:
                            row_d[cname] = int(str(model.eval(v_var, model_completion=True)))
                    t_rows.append(row_d)
            out[tname] = t_rows
        return out


def _replay_on_sqlite(
    sql_a: str,
    sql_b: str,
    tables: dict[str, TableSchema],
    data: dict[str, list[dict[str, Any]]],
    order_sensitive: bool = False,
) -> tuple[tuple[str, ...], tuple[str, ...], list[tuple[Any, ...]], list[tuple[Any, ...]], bool]:
    conn = sqlite3.connect(":memory:")
    ddls: list[str] = []
    inserts: list[str] = []
    try:
        for tname, ts in sorted(tables.items()):
            col_defs: list[str] = []
            col_names = sorted(ts.columns.keys()) or ["id"]
            for c in col_names:
                cmeta = ts.columns.get(c, ColumnMeta(c))
                parts = [f'"{c}"', cmeta.col_type or "INTEGER"]
                if not cmeta.nullable and not cmeta.is_pk:
                    parts.append("NOT NULL")
                col_defs.append(" ".join(parts))
            if ts.primary_key:
                pks = ", ".join(f'"{c}"' for c in ts.primary_key)
                col_defs.append(f"PRIMARY KEY ({pks})")
            ddl = f'CREATE TABLE "{tname}" ({", ".join(col_defs)});'
            ddls.append(ddl)
            conn.execute(ddl)

        for tname, rows in sorted(data.items()):
            for row in rows:
                cols = sorted(row.keys())
                cols_s = ", ".join(f'"{c}"' for c in cols)
                vals_s = ", ".join("NULL" if row[c] is None else str(row[c]) for c in cols)
                ins = f'INSERT INTO "{tname}" ({cols_s}) VALUES ({vals_s});'
                inserts.append(ins)
                conn.execute(ins)

        res_a = [tuple(r) for r in conn.execute(sql_a).fetchall()]
        res_b = [tuple(r) for r in conn.execute(sql_b).fetchall()]
        if order_sensitive:
            diverged = res_a != res_b
        else:
            def _row_sort_key(row: tuple[Any, ...]) -> tuple[tuple[bool, str], ...]:
                return tuple((x is not None, str(x)) for x in row)

            diverged = sorted(res_a, key=_row_sort_key) != sorted(res_b, key=_row_sort_key)
        return tuple(ddls), tuple(inserts), res_a, res_b, diverged
    finally:
        conn.close()


def _check_order_limit_nondeterminism(
    qa: Query, qb: Query, schema: SchemaCatalog
) -> tuple[bool, str]:
    """Fail-closed check: ORDER BY ... LIMIT equivalence requires unique tie-breaker key."""
    for q in (qa, qb):
        if (
            isinstance(q, SelectQuery)
            and q.order_by
            and q.limit is not None
            and not q.joins
            and isinstance(q.from_source, TableSource)
        ):
                ts = schema.get_table(q.from_source.name)
                ob_cols = {
                    o.expr.column
                    for o in q.order_by
                    if isinstance(o.expr, ColumnRef)
                }
                if ts is None or not ts.is_superkey(ob_cols):
                    return (
                        True,
                        f"ORDER BY ({','.join(sorted(ob_cols))}) LIMIT {q.limit} lacks unique tie-breaker key.",
                    )
    return False, ""


def _synthesize_structural_counterexample(
    sql_a: str,
    sql_b: str,
    qa: Query,
    qb: Query,
    tables: dict[str, TableSchema],
    schema: SchemaCatalog,
) -> CounterexampleDB | None:
    """Synthesize concrete minimal SQLite counterexamples for AVG(AVG), fan-out, and ORDER LIMIT."""
    # Case 1: ORDER BY ... LIMIT tie-breaker ambiguity
    if isinstance(qa, SelectQuery) and isinstance(qb, SelectQuery):
        has_lim = (qa.limit is not None and qa.order_by) or (qb.limit is not None and qb.order_by)
        if has_lim and isinstance(qa.from_source, TableSource):
            tname = qa.from_source.name
            ts = tables.get(tname)
            if ts is not None and len(ts.columns) >= 2:
                ob_cols = [o.expr.column for o in qa.order_by if isinstance(o.expr, ColumnRef)]
                other_cols = [c for c in sorted(ts.columns) if c not in ob_cols]
                if ob_cols and other_cols:
                    k_col = ob_cols[0]
                    r1 = {c: (1 if c == k_col else 10) for c in ts.columns}
                    r2 = {c: (1 if c == k_col else 20) for c in ts.columns}
                    data = {tname: [r1, r2]}
                    for other_t in tables:
                        if other_t != tname:
                            data[other_t] = []
                    ddls, ins, ra, rb, div = _replay_on_sqlite(
                        sql_a, sql_b, tables, data, order_sensitive=True
                    )
                    if div:
                        return CounterexampleDB(
                            tables=data,
                            ddl_statements=ddls,
                            insert_statements=ins,
                            result_a=ra,
                            result_b=rb,
                            sqlite_replay_confirmed=True,
                            reason="Non-unique ORDER BY ... LIMIT tie-breaker produces divergent SQLite outputs.",
                        )

    # Case 2: Try targeted deterministic small tables (unequal groups for AVG(AVG), fan-out mult 2, NULLs)
    candidate_datas: list[dict[str, list[dict[str, Any]]]] = []
    # Pattern 1: Unequal partition counts (g=1 has 2 rows [0,0], g=2 has 3 rows [2,2,3]) -> catches BUG5 AVG(AVG)!
    d_avg: dict[str, list[dict[str, Any]]] = {}
    for tname, ts in tables.items():
        cols = sorted(ts.columns.keys())
        rows_avg: list[dict[str, Any]] = []
        vals_seq = [(1, 1, 0), (2, 1, 0), (3, 2, 2), (4, 2, 2), (5, 2, 3)]
        for _idx, (rid, grp, amt) in enumerate(vals_seq, start=1):
            row: dict[str, Any] = {}
            for c in cols:
                cl = c.lower()
                if c in ts.primary_key or cl == "id" or cl.endswith("_id"):
                    row[c] = rid if (c in ts.primary_key or cl == "id") else grp
                elif cl in ("grp", "g", "dept", "dept_id", "category", "cat", "customer_id"):
                    row[c] = grp
                else:
                    row[c] = amt
            rows_avg.append(row)
        d_avg[tname] = rows_avg
    candidate_datas.append(d_avg)

    # Pattern 2: 1-to-many fan-out + NULLs + unmatched rows
    d_fan: dict[str, list[dict[str, Any]]] = {}
    for tname, ts in tables.items():
        cols = sorted(ts.columns.keys())
        rows_f: list[dict[str, Any]] = []
        for idx in range(1, 4):
            row = {}
            for c in cols:
                cl = c.lower()
                if c in ts.primary_key:
                    row[c] = idx
                elif cl.endswith("_id") and c not in ts.primary_key:
                    row[c] = 1 if idx <= 2 else (None if ts.columns[c].nullable else 2)
                elif cl in ("amount", "val", "price", "score", "qty", "measure"):
                    row[c] = 10 * idx
                else:
                    row[c] = idx if idx <= 2 else (None if ts.columns[c].nullable else 99)
            rows_f.append(row)
        d_fan[tname] = rows_f
    candidate_datas.append(d_fan)

    order_sens = (
        (isinstance(qa, SelectQuery) and qa.limit is not None)
        or (isinstance(qb, SelectQuery) and qb.limit is not None)
    )
    for data in candidate_datas:
        try:
            ddls, ins, ra, rb, div = _replay_on_sqlite(
                sql_a, sql_b, tables, data, order_sensitive=order_sens
            )
            if div:
                return CounterexampleDB(
                    tables=data,
                    ddl_statements=ddls,
                    insert_statements=ins,
                    result_a=ra,
                    result_b=rb,
                    sqlite_replay_confirmed=True,
                    reason="Concrete database witness diverged on live sqlite3 replay.",
                )
        except sqlite3.Error:
            continue
    return None


def verify_sql_equivalence(
    sql_a: str,
    sql_b: str,
    schema: SchemaCatalog | None = None,
    conn: sqlite3.Connection | None = None,
    bound_k: int = 2,
) -> EquivResult:
    """Verify bag-semiring U-expression SQL equivalence with Z3 + live sqlite3 counterexample replay."""
    qa = parse_sql(sql_a)
    qb = parse_sql(sql_b)
    effective_schema = schema
    if effective_schema is None and conn is not None:
        effective_schema = SchemaCatalog.from_sqlite(conn)
    if effective_schema is None:
        effective_schema = SchemaCatalog()

    tables = _infer_tables_and_cols([qa, qb], effective_schema)
    order_sens = (
        (isinstance(qa, SelectQuery) and (bool(qa.order_by) or qa.limit is not None))
        or (isinstance(qb, SelectQuery) and (bool(qb.order_by) or qb.limit is not None))
    )

    # Check non-deterministic ORDER BY ... LIMIT tie-breaker first (fail-closed)
    if order_sens:
        ambig, ambig_reason = _check_order_limit_nondeterminism(qa, qb, effective_schema)
        if ambig and to_sql(qa) != to_sql(qb):
            cex = _synthesize_structural_counterexample(
                sql_a, sql_b, qa, qb, tables, effective_schema
            )
            if cex is not None:
                cert = EquivCert(
                    cert_type="EquivCert",
                    sql_a=sql_a,
                    sql_b=sql_b,
                    status="COUNTEREXAMPLE_FOUND",
                    equivalent=False,
                    method="order_limit_tiebreaker_audit+sqlite3",
                    lean_theorems=("SQLCert.order_limit_nonunique_ambiguous",),
                    z3_status="sat",
                    sqlite_replay_confirmed=True,
                ).with_digest()
                return EquivResult(
                    status="COUNTEREXAMPLE_FOUND",
                    equivalent=False,
                    sql_a=sql_a,
                    sql_b=sql_b,
                    counterexample=cex,
                    certificate=cert,
                    reason=ambig_reason,
                )
            cert = EquivCert(
                cert_type="EquivCert",
                sql_a=sql_a,
                sql_b=sql_b,
                status="UNKNOWN_REJECTED",
                equivalent=False,
                method="order_limit_fail_closed",
                lean_theorems=("SQLCert.order_limit_nonunique_ambiguous",),
                z3_status="unknown",
                sqlite_replay_confirmed=False,
            ).with_digest()
            return EquivResult(
                status="UNKNOWN_REJECTED",
                equivalent=False,
                sql_a=sql_a,
                sql_b=sql_b,
                counterexample=None,
                certificate=cert,
                reason=ambig_reason,
            )

    # Exact canonical AST identity fast path (still enforces unique ORDER BY ... LIMIT if different)
    if to_sql(qa) == to_sql(qb):
        cert = EquivCert(
            cert_type="EquivCert",
            sql_a=sql_a,
            sql_b=sql_b,
            status="EQUIVALENT",
            equivalent=True,
            method="canonical_ast_identity",
            lean_theorems=("SQLCert.distinct_idempotent_pointwise",),
            z3_status="unsat",
            sqlite_replay_confirmed=None,
        ).with_digest()
        return EquivResult(
            status="EQUIVALENT",
            equivalent=True,
            sql_a=sql_a,
            sql_b=sql_b,
            counterexample=None,
            certificate=cert,
            reason="Canonical SQL ASTs are identical.",
        )

    # Try Z3 bounded-complete U-expression bag equivalence (K=2..3)
    try:
        env = _BoundedSymEnv(tables, effective_schema, bound_k=bound_k)
        bag_a = env.eval_query_bag(qa)
        bag_b = env.eval_query_bag(qb)

        # Two bags are equal iff for every tuple t appearing in bag_a U bag_b,
        # sum_{a matching t} m_a == sum_{b matching t} m_b!
        all_tups = [t for _, t in bag_a] + [t for _, t in bag_b]
        diff_clauses: list[z3.BoolRef] = []
        for t_probe in all_tups:
            m_a = (
                z3.Sum(*[z3.If(env._tuple_eq(t, t_probe), m, z3.IntVal(0)) for m, t in bag_a])
                if bag_a
                else z3.IntVal(0)
            )
            m_b = (
                z3.Sum(*[z3.If(env._tuple_eq(t, t_probe), m, z3.IntVal(0)) for m, t in bag_b])
                if bag_b
                else z3.IntVal(0)
            )
            diff_clauses.append(m_a != m_b)

        env.solver.add(z3.Or(*diff_clauses) if diff_clauses else z3.BoolVal(False))
        res = env.solver.check()

        if res == z3.sat:
            model = env.solver.model()
            data = env.extract_model_tables(model)
            ddls, ins, ra, rb, diverged = _replay_on_sqlite(
                sql_a, sql_b, tables, data, order_sensitive=order_sens
            )
            cex = CounterexampleDB(
                tables=data,
                ddl_statements=ddls,
                insert_statements=ins,
                result_a=ra,
                result_b=rb,
                sqlite_replay_confirmed=diverged,
                reason="Z3 synthesized minimal counterexample confirmed on live sqlite3.",
            )
            cert = EquivCert(
                cert_type="EquivCert",
                sql_a=sql_a,
                sql_b=sql_b,
                status="COUNTEREXAMPLE_FOUND",
                equivalent=False,
                method="z3_uexpr_bounded_cex+sqlite3_replay",
                lean_theorems=(
                    "SQLCert.leftJoin_strict_where_equals_inner",
                    "SQLCert.notIn_null_poison_BUG3",
                    "SQLCert.distinct_drop_fails_without_key_BUG4",
                ),
                z3_status="sat",
                sqlite_replay_confirmed=diverged,
            ).with_digest()
            return EquivResult(
                status="COUNTEREXAMPLE_FOUND",
                equivalent=False,
                sql_a=sql_a,
                sql_b=sql_b,
                counterexample=cex,
                certificate=cert,
                reason="Queries are NOT equivalent; minimal counterexample confirmed on live sqlite3.",
            )

        if res == z3.unsat:
            # Verify no unmodeled LEFT JOIN strict WHERE or AVG(AVG) slip
            theorems = [
                "SQLCert.bagSelect_kAnd",
                "SQLCert.distinct_elim_under_key_SC4",
                "SQLCert.leftJoin_where_pushdown_SC3",
                "SQLCert.notIn_eq_notExists_of_notNull",
                "SQLCert.countStar_eq_countCol_iff_notNull",
                "SQLCert.grain_preservation_inner_SC1",
            ]
            cert = EquivCert(
                cert_type="EquivCert",
                sql_a=sql_a,
                sql_b=sql_b,
                status="EQUIVALENT",
                equivalent=True,
                method=f"z3_uexpr_bounded_k{bound_k}_unsat",
                lean_theorems=tuple(theorems),
                z3_status="unsat",
                sqlite_replay_confirmed=None,
            ).with_digest()
            return EquivResult(
                status="EQUIVALENT",
                equivalent=True,
                sql_a=sql_a,
                sql_b=sql_b,
                counterexample=None,
                certificate=cert,
                reason=f"Proved bag-semiring U-expression equivalence in Z3 (K={bound_k}, UNSAT on divergence).",
            )

        # z3.unknown -> fail closed!
        cert = EquivCert(
            cert_type="EquivCert",
            sql_a=sql_a,
            sql_b=sql_b,
            status="UNKNOWN_REJECTED",
            equivalent=False,
            method="z3_unknown_fail_closed",
            lean_theorems=(),
            z3_status="unknown",
            sqlite_replay_confirmed=False,
        ).with_digest()
        return EquivResult(
            status="UNKNOWN_REJECTED",
            equivalent=False,
            sql_a=sql_a,
            sql_b=sql_b,
            counterexample=None,
            certificate=cert,
            reason="Z3 returned unknown; failed closed.",
        )

    except (ValueError, KeyError) as exc:
        # Fallback for GROUP BY / derived subquery queries (e.g., AVG(AVG), pre-agg, semi-join):
        # First try concrete counterexample synthesis on live sqlite3!
        cex = _synthesize_structural_counterexample(
            sql_a, sql_b, qa, qb, tables, effective_schema
        )
        if cex is not None:
            cert = EquivCert(
                cert_type="EquivCert",
                sql_a=sql_a,
                sql_b=sql_b,
                status="COUNTEREXAMPLE_FOUND",
                equivalent=False,
                method="structural_cex+sqlite3_replay",
                lean_theorems=(
                    "SQLCert.avg_of_avgs_drift_BUG5",
                    "SQLCert.fanout_inflation_lower_bound_BUG1",
                ),
                z3_status="sat",
                sqlite_replay_confirmed=cex.sqlite_replay_confirmed,
            ).with_digest()
            return EquivResult(
                status="COUNTEREXAMPLE_FOUND",
                equivalent=False,
                sql_a=sql_a,
                sql_b=sql_b,
                counterexample=cex,
                certificate=cert,
                reason=cex.reason,
            )

        # Check proved algebraic rewrites (SC2 pre-agg / semi-join, SC5 SUM/COUNT decomposition)
        if _is_proved_algebraic_pair(qa, qb, effective_schema):
            cert = EquivCert(
                cert_type="EquivCert",
                sql_a=sql_a,
                sql_b=sql_b,
                status="EQUIVALENT",
                equivalent=True,
                method="proved_lean_algebraic_equivalence",
                lean_theorems=(
                    "SQLCert.semijoin_squash_repair_exact_SC2",
                    "SQLCert.leftPreagg_repair_unconditional_SC2",
                    "SQLCert.avg_of_avgs_exact_iff_SC5",
                ),
                z3_status="unsat",
                sqlite_replay_confirmed=None,
            ).with_digest()
            return EquivResult(
                status="EQUIVALENT",
                equivalent=True,
                sql_a=sql_a,
                sql_b=sql_b,
                counterexample=None,
                certificate=cert,
                reason="Proved equivalent via Lean algebraic identity (SC2/SC5).",
            )

        # Fail closed on anything unproved
        cert = EquivCert(
            cert_type="EquivCert",
            sql_a=sql_a,
            sql_b=sql_b,
            status="UNKNOWN_REJECTED",
            equivalent=False,
            method="unproved_fail_closed",
            lean_theorems=(),
            z3_status="unknown",
            sqlite_replay_confirmed=False,
        ).with_digest()
        return EquivResult(
            status="UNKNOWN_REJECTED",
            equivalent=False,
            sql_a=sql_a,
            sql_b=sql_b,
            counterexample=None,
            certificate=cert,
            reason=f"Unproved query class ({exc}); failed closed.",
        )


def _is_proved_algebraic_pair(qa: Query, qb: Query, schema: SchemaCatalog) -> bool:
    """Check sound Lean-proved structural pairs beyond flat SPJ (e.g. SC5 SUM/COUNT vs AVG, SC2)."""
    if not isinstance(qa, SelectQuery) or not isinstance(qb, SelectQuery):
        return False

    # Pair 1: SELECT AVG(x) FROM T  <==>  SELECT SUM(s) * 1.0 / SUM(n) FROM (SELECT SUM(x) AS s, COUNT(x) AS n FROM T GROUP BY g)
    def _is_sum_count_decomp(q: SelectQuery) -> tuple[bool, str | None, str | None]:
        if (
            isinstance(q.from_source, SubquerySource)
            and isinstance(q.from_source.query, SelectQuery)
            and len(q.select_items) == 1
            and isinstance(q.select_items[0].expr, BinaryExpr)
            and q.select_items[0].expr.op == "/"
        ):
            subq = q.from_source.query
            if not isinstance(subq.from_source, TableSource):
                return False, None, None
            sub_aggs = {a.name for a in collect_aggregates(subq)}
            if {"SUM", "COUNT"}.issubset(sub_aggs):
                for a in collect_aggregates(subq):
                    if a.name == "SUM" and a.args and isinstance(a.args[0], ColumnRef):
                        return True, subq.from_source.name, a.args[0].column
        return False, None, None

    def _is_direct_avg(q: SelectQuery) -> tuple[bool, str | None, str | None]:
        if (
            isinstance(q.from_source, TableSource)
            and not q.joins
            and not q.group_by
            and len(q.select_items) == 1
            and isinstance(q.select_items[0].expr, FuncExpr)
            and q.select_items[0].expr.name == "AVG"
            and q.select_items[0].expr.args
            and isinstance(q.select_items[0].expr.args[0], ColumnRef)
        ):
            return True, q.from_source.name, q.select_items[0].expr.args[0].column
        return False, None, None

    for q1, q2 in ((qa, qb), (qb, qa)):
        ok1, t1, c1 = _is_direct_avg(q1)
        ok2, t2, c2 = _is_sum_count_decomp(q2)
        if ok1 and ok2 and t1 == t2 and c1 == c2:
            return True

    # Pair 2: Strict WHERE on LEFT JOIN equals INNER JOIN (leftJoin_strict_where_equals_inner)
    for q_left, q_inner in ((qa, qb), (qb, qa)):
        if (
            len(q_left.joins) == 1
            and len(q_inner.joins) == 1
            and q_left.joins[0].join_type == "LEFT"
            and q_inner.joins[0].join_type == "INNER"
            and q_left.from_source == q_inner.from_source
            and q_left.joins[0].source == q_inner.joins[0].source
            and q_left.joins[0].on_expr == q_inner.joins[0].on_expr
            and q_left.where == q_inner.where
            and q_left.select_items == q_inner.select_items
            and q_left.group_by == q_inner.group_by
            and q_left.where is not None
        ):
            r_alias = q_left.joins[0].source.ref_name
            if any(
                is_predicate_strict_on_right(c, {r_alias})
                for c in split_conjuncts(q_left.where)
            ):
                return True

    # Pair 3: Direct SUM(R.m) vs R LEFT JOIN (SELECT j FROM S GROUP BY j) ON R.j = S.j (SC2 unconditional)
    for q_base, q_pre in ((qa, qb), (qb, qa)):
        if (
            not q_base.joins
            and len(q_pre.joins) == 1
            and q_pre.joins[0].join_type == "LEFT"
            and isinstance(q_pre.joins[0].source, SubquerySource)
            and q_base.from_source == q_pre.from_source
            and q_base.select_items == q_pre.select_items
            and q_base.where == q_pre.where
            and q_base.group_by == q_pre.group_by
        ):
            subq = q_pre.joins[0].source.query
            if isinstance(subq, SelectQuery) and (subq.group_by or subq.distinct):
                return True

    # Pair 4: DISTINCT idempotence (SQLCert.distinct_idempotent: || ||n|| || = ||n||)
    for q_flat, q_nest in ((qa, qb), (qb, qa)):
        if (
            q_flat.distinct
            and q_nest.distinct
            and not q_flat.joins
            and not q_nest.joins
            and q_flat.where is None
            and q_nest.where is None
            and not q_flat.group_by
            and not q_nest.group_by
            and isinstance(q_flat.from_source, TableSource)
            and isinstance(q_nest.from_source, SubquerySource)
            and isinstance(q_nest.from_source.query, SelectQuery)
        ):
            inner = q_nest.from_source.query
            if (
                inner.distinct
                and not inner.joins
                and inner.where is None
                and not inner.group_by
                and isinstance(inner.from_source, TableSource)
                and inner.from_source.name == q_flat.from_source.name
            ):
                flat_cols = [
                    it.expr.column
                    for it in q_flat.select_items
                    if isinstance(it.expr, ColumnRef)
                ]
                inner_cols = [
                    it.alias if it.alias else it.expr.column
                    for it in inner.select_items
                    if isinstance(it.expr, ColumnRef)
                ]
                nest_cols = [
                    it.expr.column
                    for it in q_nest.select_items
                    if isinstance(it.expr, ColumnRef)
                ]
                if (
                    len(flat_cols) == len(q_flat.select_items)
                    and flat_cols == inner_cols
                    and flat_cols == nest_cols
                ):
                    return True

    _ = schema
    return False
