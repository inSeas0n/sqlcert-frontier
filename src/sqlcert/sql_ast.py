"""Self-contained SQL lexer, recursive-descent AST parser, and pretty-printer.

Supports the full SQLCert verification fragment:
  - SELECT [DISTINCT] projections, aliases, aggregates (SUM, COUNT, AVG, MIN, MAX)
  - FROM table / derived subquery (SELECT ...) [AS alias]
  - INNER / LEFT [OUTER] / CROSS JOIN with ON predicates (multi-hop chains)
  - WHERE predicates (AND, OR, NOT, comparisons, IS [NOT] NULL, [NOT] IN, [NOT] EXISTS)
  - GROUP BY, HAVING, ORDER BY [ASC|DESC], LIMIT
  - Compound UNION / UNION ALL
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Literal

# ---------------------------------------------------------------------------
# AST Node Definitions
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LiteralExpr:
    value: int | float | str | None


@dataclass(frozen=True)
class ColumnRef:
    table: str | None
    column: str

    def qualified(self) -> str:
        return f"{self.table}.{self.column}" if self.table else self.column


@dataclass(frozen=True)
class StarExpr:
    table: str | None = None


@dataclass(frozen=True)
class FuncExpr:
    name: str  # UPPERCASE: SUM, COUNT, AVG, MIN, MAX, COALESCE, etc.
    args: tuple[Expr, ...]
    distinct: bool = False


@dataclass(frozen=True)
class UnaryExpr:
    op: str  # NOT, -, IS NULL, IS NOT NULL
    operand: Expr


@dataclass(frozen=True)
class BinaryExpr:
    op: str  # =, !=, <>, <, <=, >, >=, AND, OR, +, -, *, /
    left: Expr
    right: Expr


@dataclass(frozen=True)
class InSubqueryExpr:
    expr: Expr
    subquery: Query
    negated: bool = False


@dataclass(frozen=True)
class InListExpr:
    expr: Expr
    items: tuple[Expr, ...]
    negated: bool = False


@dataclass(frozen=True)
class ExistsExpr:
    subquery: Query
    negated: bool = False


Expr = (
    LiteralExpr
    | ColumnRef
    | StarExpr
    | FuncExpr
    | UnaryExpr
    | BinaryExpr
    | InSubqueryExpr
    | InListExpr
    | ExistsExpr
)


@dataclass(frozen=True)
class SelectItem:
    expr: Expr
    alias: str | None = None


@dataclass(frozen=True)
class TableSource:
    name: str
    alias: str | None = None

    @property
    def ref_name(self) -> str:
        return self.alias or self.name


@dataclass(frozen=True)
class SubquerySource:
    query: Query
    alias: str

    @property
    def ref_name(self) -> str:
        return self.alias


FromSource = TableSource | SubquerySource


@dataclass(frozen=True)
class JoinClause:
    join_type: Literal["INNER", "LEFT", "CROSS"]
    source: FromSource
    on_expr: Expr | None = None


@dataclass(frozen=True)
class OrderItem:
    expr: Expr
    direction: Literal["ASC", "DESC"] = "ASC"


@dataclass(frozen=True)
class SelectQuery:
    select_items: tuple[SelectItem, ...]
    distinct: bool = False
    from_source: FromSource | None = None
    joins: tuple[JoinClause, ...] = field(default_factory=tuple)
    where: Expr | None = None
    group_by: tuple[Expr, ...] = field(default_factory=tuple)
    having: Expr | None = None
    order_by: tuple[OrderItem, ...] = field(default_factory=tuple)
    limit: int | None = None


@dataclass(frozen=True)
class CompoundQuery:
    op: Literal["UNION", "UNION ALL"]
    left: Query
    right: Query
    order_by: tuple[OrderItem, ...] = field(default_factory=tuple)
    limit: int | None = None


Query = SelectQuery | CompoundQuery


class SQLParseError(ValueError):
    """Raised when SQL input violates supported syntax."""


# ---------------------------------------------------------------------------
# Lexer
# ---------------------------------------------------------------------------

_KEYWORDS = frozenset(
    {
        "SELECT",
        "DISTINCT",
        "FROM",
        "AS",
        "INNER",
        "LEFT",
        "OUTER",
        "CROSS",
        "JOIN",
        "ON",
        "WHERE",
        "GROUP",
        "BY",
        "HAVING",
        "ORDER",
        "ASC",
        "DESC",
        "LIMIT",
        "AND",
        "OR",
        "NOT",
        "IS",
        "NULL",
        "IN",
        "EXISTS",
        "UNION",
        "ALL",
        "TRUE",
        "FALSE",
    }
)


@dataclass(frozen=True)
class _Token:
    kind: str  # KW, IDENT, NUM, STR, OP, PUNC, EOF
    text: str
    pos: int


def _tokenize(sql: str) -> list[_Token]:
    tokens: list[_Token] = []
    i = 0
    n = len(sql)
    while i < n:
        ch = sql[i]
        if ch.isspace():
            i += 1
            continue
        if ch == "-" and i + 1 < n and sql[i + 1] == "-":
            i += 2
            while i < n and sql[i] != "\n":
                i += 1
            continue
        if ch == "/" and i + 1 < n and sql[i + 1] == "*":
            end = sql.find("*/", i + 2)
            if end == -1:
                raise SQLParseError(f"Unterminated block comment at {i}")
            i = end + 2
            continue
        if ch == "'":
            start = i
            i += 1
            buf: list[str] = []
            while i < n:
                if sql[i] == "'":
                    if i + 1 < n and sql[i + 1] == "'":
                        buf.append("'")
                        i += 2
                    else:
                        i += 1
                        break
                else:
                    buf.append(sql[i])
                    i += 1
            else:
                raise SQLParseError(f"Unterminated string literal at {start}")
            tokens.append(_Token("STR", "".join(buf), start))
            continue
        if ch == '"':
            start = i
            i += 1
            buf_q: list[str] = []
            while i < n and sql[i] != '"':
                buf_q.append(sql[i])
                i += 1
            if i >= n:
                raise SQLParseError(f"Unterminated quoted identifier at {start}")
            i += 1
            tokens.append(_Token("IDENT", "".join(buf_q), start))
            continue
        if ch.isdigit():
            start = i
            while i < n and sql[i].isdigit():
                i += 1
            if i < n and sql[i] == "." and i + 1 < n and sql[i + 1].isdigit():
                i += 1
                while i < n and sql[i].isdigit():
                    i += 1
            tokens.append(_Token("NUM", sql[start:i], start))
            continue
        if ch.isalpha() or ch == "_":
            start = i
            while i < n and (sql[i].isalnum() or sql[i] == "_"):
                i += 1
            word = sql[start:i]
            up = word.upper()
            if up in _KEYWORDS:
                tokens.append(_Token("KW", up, start))
            else:
                tokens.append(_Token("IDENT", word, start))
            continue
        two = sql[i : i + 2]
        if two in ("!=", "<>", "<=", ">="):
            tokens.append(_Token("OP", two, i))
            i += 2
            continue
        if ch in ("=", "<", ">", "+", "-", "*", "/"):
            tokens.append(_Token("OP", ch, i))
            i += 1
            continue
        if ch in ("(", ")", ",", ".", ";"):
            tokens.append(_Token("PUNC", ch, i))
            i += 1
            continue
        raise SQLParseError(f"Unexpected character {ch!r} at {i}")
    tokens.append(_Token("EOF", "", n))
    return tokens


# ---------------------------------------------------------------------------
# Recursive-Descent Parser
# ---------------------------------------------------------------------------


class _Parser:
    def __init__(self, tokens: list[_Token]) -> None:
        self.tokens = tokens
        self.pos = 0

    def peek(self, offset: int = 0) -> _Token:
        idx = min(self.pos + offset, len(self.tokens) - 1)
        return self.tokens[idx]

    def consume(self) -> _Token:
        tok = self.tokens[self.pos]
        self.pos += 1
        return tok

    def match_kw(self, kw: str) -> bool:
        tok = self.peek()
        if tok.kind == "KW" and tok.text == kw:
            self.pos += 1
            return True
        return False

    def expect_kw(self, kw: str) -> None:
        if not self.match_kw(kw):
            tok = self.peek()
            raise SQLParseError(f"Expected keyword {kw} at pos {tok.pos}, got {tok.text!r}")

    def match_punc(self, p: str) -> bool:
        tok = self.peek()
        if tok.kind == "PUNC" and tok.text == p:
            self.pos += 1
            return True
        return False

    def expect_punc(self, p: str) -> None:
        if not self.match_punc(p):
            tok = self.peek()
            raise SQLParseError(f"Expected {p!r} at pos {tok.pos}, got {tok.text!r}")

    def parse_query(self) -> Query:
        left: Query = self.parse_select()
        while self.match_kw("UNION"):
            is_all = self.match_kw("ALL")
            op: Literal["UNION", "UNION ALL"] = "UNION ALL" if is_all else "UNION"
            right = self.parse_select()
            left = CompoundQuery(op=op, left=left, right=right)
        return left

    def parse_select(self) -> SelectQuery:
        self.expect_kw("SELECT")
        distinct = self.match_kw("DISTINCT")
        items: list[SelectItem] = [self.parse_select_item()]
        while self.match_punc(","):
            items.append(self.parse_select_item())

        from_source: FromSource | None = None
        joins: list[JoinClause] = []
        if self.match_kw("FROM"):
            from_source = self.parse_from_source()
            while True:
                if self.match_kw("INNER"):
                    self.expect_kw("JOIN")
                    src = self.parse_from_source()
                    self.expect_kw("ON")
                    on_expr = self.parse_expr()
                    joins.append(JoinClause("INNER", src, on_expr))
                elif self.match_kw("LEFT"):
                    self.match_kw("OUTER")
                    self.expect_kw("JOIN")
                    src = self.parse_from_source()
                    self.expect_kw("ON")
                    on_expr = self.parse_expr()
                    joins.append(JoinClause("LEFT", src, on_expr))
                elif self.match_kw("CROSS"):
                    self.expect_kw("JOIN")
                    src = self.parse_from_source()
                    joins.append(JoinClause("CROSS", src, None))
                elif self.match_kw("JOIN"):
                    src = self.parse_from_source()
                    self.expect_kw("ON")
                    on_expr = self.parse_expr()
                    joins.append(JoinClause("INNER", src, on_expr))
                elif self.match_punc(","):
                    src = self.parse_from_source()
                    joins.append(JoinClause("CROSS", src, None))
                else:
                    break

        where_expr: Expr | None = None
        if self.match_kw("WHERE"):
            where_expr = self.parse_expr()

        group_by: list[Expr] = []
        if self.match_kw("GROUP"):
            self.expect_kw("BY")
            group_by.append(self.parse_expr())
            while self.match_punc(","):
                group_by.append(self.parse_expr())

        having_expr: Expr | None = None
        if self.match_kw("HAVING"):
            having_expr = self.parse_expr()

        order_by: list[OrderItem] = []
        if self.match_kw("ORDER"):
            self.expect_kw("BY")
            order_by.append(self.parse_order_item())
            while self.match_punc(","):
                order_by.append(self.parse_order_item())

        limit_val: int | None = None
        if self.match_kw("LIMIT"):
            tok = self.consume()
            if tok.kind != "NUM" or "." in tok.text:
                raise SQLParseError(f"Expected integer LIMIT at pos {tok.pos}")
            limit_val = int(tok.text)

        return SelectQuery(
            select_items=tuple(items),
            distinct=distinct,
            from_source=from_source,
            joins=tuple(joins),
            where=where_expr,
            group_by=tuple(group_by),
            having=having_expr,
            order_by=tuple(order_by),
            limit=limit_val,
        )

    def parse_select_item(self) -> SelectItem:
        expr = self.parse_expr()
        alias: str | None = None
        if self.match_kw("AS"):
            alias = self.parse_ident()
        elif self.peek().kind == "IDENT":
            alias = self.consume().text
        return SelectItem(expr=expr, alias=alias)

    def parse_from_source(self) -> FromSource:
        if self.match_punc("("):
            subq = self.parse_query()
            self.expect_punc(")")
            self.match_kw("AS")
            alias = self.parse_ident()
            return SubquerySource(query=subq, alias=alias)
        name = self.parse_ident()
        alias: str | None = None
        if self.match_kw("AS"):
            alias = self.parse_ident()
        elif self.peek().kind == "IDENT":
            alias = self.consume().text
        return TableSource(name=name, alias=alias)

    def parse_order_item(self) -> OrderItem:
        expr = self.parse_expr()
        direction: Literal["ASC", "DESC"] = "ASC"
        if self.match_kw("ASC"):
            direction = "ASC"
        elif self.match_kw("DESC"):
            direction = "DESC"
        return OrderItem(expr=expr, direction=direction)

    def parse_ident(self) -> str:
        tok = self.peek()
        if tok.kind == "IDENT":
            return self.consume().text
        raise SQLParseError(f"Expected identifier at pos {tok.pos}, got {tok.text!r}")

    def parse_expr(self) -> Expr:
        return self.parse_or()

    def parse_or(self) -> Expr:
        left = self.parse_and()
        while self.match_kw("OR"):
            right = self.parse_and()
            left = BinaryExpr("OR", left, right)
        return left

    def parse_and(self) -> Expr:
        left = self.parse_not()
        while self.match_kw("AND"):
            right = self.parse_not()
            left = BinaryExpr("AND", left, right)
        return left

    def parse_not(self) -> Expr:
        if self.match_kw("NOT"):
            if self.match_kw("EXISTS"):
                self.expect_punc("(")
                subq = self.parse_query()
                self.expect_punc(")")
                return ExistsExpr(subquery=subq, negated=True)
            return UnaryExpr("NOT", self.parse_not())
        return self.parse_comparison()

    def parse_comparison(self) -> Expr:
        left = self.parse_additive()
        tok = self.peek()
        if tok.kind == "KW" and tok.text == "IS":
            self.consume()
            neg = self.match_kw("NOT")
            self.expect_kw("NULL")
            return UnaryExpr("IS NOT NULL" if neg else "IS NULL", left)
        if tok.kind == "KW" and tok.text == "NOT" and self.peek(1).kind == "KW" and self.peek(1).text == "IN":
            self.consume()
            self.consume()
            return self._parse_in_rhs(left, negated=True)
        if tok.kind == "KW" and tok.text == "IN":
            self.consume()
            return self._parse_in_rhs(left, negated=False)
        if tok.kind == "OP" and tok.text in ("=", "!=", "<>", "<", "<=", ">", ">="):
            op = self.consume().text
            if op == "<>":
                op = "!="
            right = self.parse_additive()
            return BinaryExpr(op, left, right)
        return left

    def _parse_in_rhs(self, left: Expr, negated: bool) -> Expr:
        self.expect_punc("(")
        if self.peek().kind == "KW" and self.peek().text == "SELECT":
            subq = self.parse_query()
            self.expect_punc(")")
            return InSubqueryExpr(expr=left, subquery=subq, negated=negated)
        items: list[Expr] = [self.parse_expr()]
        while self.match_punc(","):
            items.append(self.parse_expr())
        self.expect_punc(")")
        return InListExpr(expr=left, items=tuple(items), negated=negated)

    def parse_additive(self) -> Expr:
        left = self.parse_multiplicative()
        while self.peek().kind == "OP" and self.peek().text in ("+", "-"):
            op = self.consume().text
            right = self.parse_multiplicative()
            left = BinaryExpr(op, left, right)
        return left

    def parse_multiplicative(self) -> Expr:
        left = self.parse_primary()
        while self.peek().kind == "OP" and self.peek().text in ("*", "/"):
            op = self.consume().text
            right = self.parse_primary()
            left = BinaryExpr(op, left, right)
        return left

    def parse_primary(self) -> Expr:
        tok = self.peek()
        if tok.kind == "OP" and tok.text == "-":
            self.consume()
            return UnaryExpr("-", self.parse_primary())
        if tok.kind == "OP" and tok.text == "*":
            self.consume()
            return StarExpr(None)
        if tok.kind == "KW" and tok.text == "NULL":
            self.consume()
            return LiteralExpr(None)
        if tok.kind == "KW" and tok.text == "TRUE":
            self.consume()
            return LiteralExpr(1)
        if tok.kind == "KW" and tok.text == "FALSE":
            self.consume()
            return LiteralExpr(0)
        if tok.kind == "KW" and tok.text == "EXISTS":
            self.consume()
            self.expect_punc("(")
            subq = self.parse_query()
            self.expect_punc(")")
            return ExistsExpr(subquery=subq, negated=False)
        if tok.kind == "NUM":
            self.consume()
            val: int | float = float(tok.text) if "." in tok.text else int(tok.text)
            return LiteralExpr(val)
        if tok.kind == "STR":
            self.consume()
            return LiteralExpr(tok.text)
        if tok.kind == "PUNC" and tok.text == "(":
            self.consume()
            expr = self.parse_expr()
            self.expect_punc(")")
            return expr
        if tok.kind == "IDENT":
            ident = self.consume().text
            if self.match_punc("("):
                distinct = self.match_kw("DISTINCT")
                args: list[Expr] = []
                if not self.match_punc(")"):
                    args.append(self.parse_expr())
                    while self.match_punc(","):
                        args.append(self.parse_expr())
                    self.expect_punc(")")
                return FuncExpr(name=ident.upper(), args=tuple(args), distinct=distinct)
            if self.match_punc("."):
                if self.peek().kind == "OP" and self.peek().text == "*":
                    self.consume()
                    return StarExpr(table=ident)
                col = self.parse_ident()
                return ColumnRef(table=ident, column=col)
            return ColumnRef(table=None, column=ident)
        raise SQLParseError(f"Unexpected token {tok.text!r} ({tok.kind}) at pos {tok.pos}")


def parse_sql(sql: str) -> Query:
    """Parse a SQL query string into an immutable AST."""
    tokens = _tokenize(sql)
    parser = _Parser(tokens)
    query = parser.parse_query()
    while parser.match_punc(";"):
        pass
    if parser.peek().kind != "EOF":
        tok = parser.peek()
        raise SQLParseError(f"Trailing token {tok.text!r} at pos {tok.pos}")
    return query


# ---------------------------------------------------------------------------
# Pretty-Printer (Valid SQLite SQL)
# ---------------------------------------------------------------------------


def expr_to_sql(expr: Expr) -> str:
    if isinstance(expr, LiteralExpr):
        if expr.value is None:
            return "NULL"
        if isinstance(expr.value, str):
            escaped = expr.value.replace("'", "''")
            return f"'{escaped}'"
        return str(expr.value)
    if isinstance(expr, ColumnRef):
        return expr.qualified()
    if isinstance(expr, StarExpr):
        return f"{expr.table}.*" if expr.table else "*"
    if isinstance(expr, FuncExpr):
        inner = ", ".join(expr_to_sql(a) for a in expr.args)
        prefix = "DISTINCT " if expr.distinct else ""
        return f"{expr.name}({prefix}{inner})"
    if isinstance(expr, UnaryExpr):
        if expr.op in ("IS NULL", "IS NOT NULL"):
            return f"{expr_to_sql(expr.operand)} {expr.op}"
        if expr.op == "NOT":
            return f"NOT ({expr_to_sql(expr.operand)})"
        return f"-{expr_to_sql(expr.operand)}"
    if isinstance(expr, BinaryExpr):
        left_s = expr_to_sql(expr.left)
        right_s = expr_to_sql(expr.right)
        if expr.op in ("AND", "OR"):
            if isinstance(expr.left, BinaryExpr) and expr.left.op != expr.op and expr.left.op in ("AND", "OR"):
                left_s = f"({left_s})"
            if isinstance(expr.right, BinaryExpr) and expr.right.op != expr.op and expr.right.op in ("AND", "OR"):
                right_s = f"({right_s})"
        return f"{left_s} {expr.op} {right_s}"
    if isinstance(expr, InSubqueryExpr):
        kw = "NOT IN" if expr.negated else "IN"
        return f"{expr_to_sql(expr.expr)} {kw} ({to_sql(expr.subquery)})"
    if isinstance(expr, InListExpr):
        kw = "NOT IN" if expr.negated else "IN"
        items_s = ", ".join(expr_to_sql(i) for i in expr.items)
        return f"{expr_to_sql(expr.expr)} {kw} ({items_s})"
    if isinstance(expr, ExistsExpr):
        kw = "NOT EXISTS" if expr.negated else "EXISTS"
        return f"{kw} ({to_sql(expr.subquery)})"
    raise TypeError(f"Unsupported expr: {type(expr)}")


def _source_to_sql(src: FromSource) -> str:
    if isinstance(src, TableSource):
        return f"{src.name} AS {src.alias}" if src.alias else src.name
    return f"({to_sql(src.query)}) AS {src.alias}"


def to_sql(query: Query) -> str:
    """Pretty-print a SQLCert AST into canonical executable SQL."""
    if isinstance(query, CompoundQuery):
        parts = [f"{to_sql(query.left)} {query.op} {to_sql(query.right)}"]
        if query.order_by:
            ob = ", ".join(f"{expr_to_sql(o.expr)} {o.direction}" for o in query.order_by)
            parts.append(f"ORDER BY {ob}")
        if query.limit is not None:
            parts.append(f"LIMIT {query.limit}")
        return " ".join(parts)

    parts_s: list[str] = ["SELECT"]
    if query.distinct:
        parts_s.append("DISTINCT")
    sel = []
    for item in query.select_items:
        s = expr_to_sql(item.expr)
        if item.alias:
            s = f"{s} AS {item.alias}"
        sel.append(s)
    parts_s.append(", ".join(sel))
    if query.from_source is not None:
        parts_s.append("FROM")
        parts_s.append(_source_to_sql(query.from_source))
    for jc in query.joins:
        if jc.join_type == "CROSS":
            parts_s.append(f"CROSS JOIN {_source_to_sql(jc.source)}")
        else:
            on_s = expr_to_sql(jc.on_expr) if jc.on_expr is not None else "1 = 1"
            parts_s.append(f"{jc.join_type} JOIN {_source_to_sql(jc.source)} ON {on_s}")
    if query.where is not None:
        parts_s.append(f"WHERE {expr_to_sql(query.where)}")
    if query.group_by:
        gb = ", ".join(expr_to_sql(g) for g in query.group_by)
        parts_s.append(f"GROUP BY {gb}")
    if query.having is not None:
        parts_s.append(f"HAVING {expr_to_sql(query.having)}")
    if query.order_by:
        ob = ", ".join(f"{expr_to_sql(o.expr)} {o.direction}" for o in query.order_by)
        parts_s.append(f"ORDER BY {ob}")
    if query.limit is not None:
        parts_s.append(f"LIMIT {query.limit}")
    return " ".join(parts_s)


# ---------------------------------------------------------------------------
# AST Traversal Helpers
# ---------------------------------------------------------------------------


def collect_column_refs(expr: Expr | None) -> list[ColumnRef]:
    if expr is None:
        return []
    out: list[ColumnRef] = []

    def _walk(e: Expr) -> None:
        if isinstance(e, ColumnRef):
            out.append(e)
        elif isinstance(e, FuncExpr):
            for a in e.args:
                _walk(a)
        elif isinstance(e, UnaryExpr):
            _walk(e.operand)
        elif isinstance(e, BinaryExpr):
            _walk(e.left)
            _walk(e.right)
        elif isinstance(e, InSubqueryExpr):
            _walk(e.expr)
        elif isinstance(e, InListExpr):
            _walk(e.expr)
            for item in e.items:
                _walk(item)

    _walk(expr)
    return out


def collect_aggregates(query: SelectQuery) -> list[FuncExpr]:
    agg_names = {"SUM", "COUNT", "AVG", "MIN", "MAX"}
    found: list[FuncExpr] = []

    def _walk(e: Expr) -> None:
        if isinstance(e, FuncExpr):
            if e.name in agg_names:
                found.append(e)
            for a in e.args:
                _walk(a)
        elif isinstance(e, UnaryExpr):
            _walk(e.operand)
        elif isinstance(e, BinaryExpr):
            _walk(e.left)
            _walk(e.right)

    for item in query.select_items:
        _walk(item.expr)
    if query.having is not None:
        _walk(query.having)
    return found


def split_conjuncts(expr: Expr | None) -> list[Expr]:
    if expr is None:
        return []
    if isinstance(expr, BinaryExpr) and expr.op == "AND":
        return split_conjuncts(expr.left) + split_conjuncts(expr.right)
    return [expr]


def combine_conjuncts(exprs: list[Expr]) -> Expr | None:
    if not exprs:
        return None
    acc = exprs[0]
    for e in exprs[1:]:
        acc = BinaryExpr("AND", acc, e)
    return acc
