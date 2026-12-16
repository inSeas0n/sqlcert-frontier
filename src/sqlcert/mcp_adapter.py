"""Zero-Dependency MCP JSON-RPC 2.0 Tool Adapter for Text-to-SQL Agents.

Exposes SQLCert's Lean-backed verification, grain-aware fan-out guard, contextual EqSat-AI
optimizer, SHA-256 certificate auditor, and guarded SQL execution with deterministic
fail-closed badges ([VERIFIED], [REPAIRED], [BLOCKED], [COUNTEREXAMPLE]).
"""

from __future__ import annotations

import json
import sqlite3
import sys
from dataclasses import asdict
from pathlib import Path
from typing import Any

from sqlcert.shim import (
    SQLCertBlockedError,
    guard_fanout,
    optimize_certified,
    verify_certificate,
    verify_equivalence,
    wrap_connection,
)
from sqlcert.uexpr import SchemaCatalog
from sqlcert.verify import verify_golden_vectors_digest

MCP_PROTOCOL_VERSION = "2024-11-05"

TOOL_DEFINITIONS: tuple[dict[str, Any], ...] = (
    {
        "name": "sqlcert_verify_equivalence",
        "description": "Verify bag/3VL/order SQL equivalence with Lean theorems & Z3 SQLite counterexamples.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "sql_a": {"type": "string"},
                "sql_b": {"type": "string"},
                "schema_ddl": {"type": "array", "items": {"type": "string"}},
            },
            "required": ["sql_a", "sql_b"],
        },
    },
    {
        "name": "sqlcert_guard_fanout",
        "description": "Detect 1-to-many / many-to-many / transitive join fan-out and synthesize SC2 repair.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "sql": {"type": "string"},
                "auto_repair": {"type": "boolean", "default": True},
                "schema_ddl": {"type": "array", "items": {"type": "string"}},
            },
            "required": ["sql"],
        },
    },
    {
        "name": "sqlcert_optimize_certified",
        "description": "Run contextual EqSat-AI optimizer emitting a SHA-256 ProofDAG RewriteCert.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "sql": {"type": "string"},
                "schema_ddl": {"type": "array", "items": {"type": "string"}},
            },
            "required": ["sql"],
        },
    },
    {
        "name": "sqlcert_verify_certificate",
        "description": "Fail-closed SHA-256 verification of EquivCert/RewriteCert/FanoutCert or golden vectors.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "certificate": {"type": "object"},
                "vectors_path": {"type": "string"},
                "sha_path": {"type": "string"},
            },
        },
    },
    {
        "name": "sqlcert_execute_guarded",
        "description": "Execute SQL (or certified rewrite) through fail-closed SQLCert sqlite3 middleware.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "sql": {"type": "string"},
                "original_sql": {"type": "string"},
                "certificate": {"type": "object"},
                "mode": {"type": "string", "enum": ["block", "repair"], "default": "block"},
            },
            "required": ["sql"],
        },
    },
)


def _schema_from_ddl(ddl_list: list[str] | None) -> SchemaCatalog | None:
    if not ddl_list:
        return None
    tmp = sqlite3.connect(":memory:")
    try:
        for stmt in ddl_list:
            tmp.execute(stmt)
        return SchemaCatalog.from_sqlite(tmp)
    finally:
        tmp.close()


def _make_tool_result(
    badge: str, payload: dict[str, Any], *, is_error: bool = False
) -> dict[str, Any]:
    out = {"badge": badge, **payload}
    return {
        "content": [
            {
                "type": "text",
                "text": f"{badge} {json.dumps(out, sort_keys=True, ensure_ascii=True)}",
            }
        ],
        "structuredContent": out,
        "isError": is_error,
    }


class SQLCertMCPServer:
    """In-process & stdio zero-dependency JSON-RPC 2.0 MCP Server for SQLCert."""

    def __init__(
        self,
        conn: sqlite3.Connection | None = None,
        schema: SchemaCatalog | None = None,
    ) -> None:
        self._conn = conn
        self._schema = schema

    def _resolve_schema(self, args: dict[str, Any]) -> SchemaCatalog | None:
        ddl_schema = _schema_from_ddl(args.get("schema_ddl"))
        if ddl_schema is not None:
            return ddl_schema
        if self._schema is not None:
            return self._schema
        if self._conn is not None:
            return SchemaCatalog.from_sqlite(self._conn)
        return None

    def _dispatch_tool(self, name: str, args: dict[str, Any]) -> dict[str, Any]:
        if name == "sqlcert_verify_equivalence":
            schema = self._resolve_schema(args)
            res = verify_equivalence(
                str(args["sql_a"]),
                str(args["sql_b"]),
                schema=schema,
                conn=self._conn,
            )
            if res.equivalent:
                return _make_tool_result(
                    "[VERIFIED]",
                    {
                        "status": res.status,
                        "equivalent": True,
                        "reason": res.reason,
                        "certificate": asdict(res.certificate),
                    },
                )
            badge = "[COUNTEREXAMPLE]" if res.counterexample is not None else "[BLOCKED]"
            return _make_tool_result(
                badge,
                {
                    "status": res.status,
                    "equivalent": False,
                    "reason": res.reason,
                    "certificate": asdict(res.certificate),
                    "counterexample": (
                        asdict(res.counterexample) if res.counterexample is not None else None
                    ),
                },
                is_error=True,
            )

        if name == "sqlcert_guard_fanout":
            schema = self._resolve_schema(args)
            auto_repair = bool(args.get("auto_repair", True))
            res = guard_fanout(
                str(args["sql"]),
                schema=schema,
                conn=self._conn,
                auto_repair=auto_repair,
            )
            if res.status == "SAFE_GRAIN":
                badge = "[VERIFIED]"
                err = False
            elif res.status == "REPAIRED":
                badge = "[REPAIRED]"
                err = False
            else:
                badge = "[BLOCKED]"
                err = True
            return _make_tool_result(
                badge,
                {
                    "status": res.status,
                    "fanout_detected": res.fanout_detected,
                    "fabricated_fd_detected": res.fabricated_fd_detected,
                    "repaired_sql": res.repaired_sql,
                    "repair_strategy": res.repair_strategy,
                    "reason": res.reason,
                    "certificate": asdict(res.certificate) if res.certificate else None,
                },
                is_error=err,
            )

        if name == "sqlcert_optimize_certified":
            schema = self._resolve_schema(args)
            res = optimize_certified(str(args["sql"]), schema=schema, conn=self._conn)
            blocked = res.status == "BLOCKED_UNSAFE_PATTERN"
            return _make_tool_result(
                "[BLOCKED]" if blocked else "[VERIFIED]",
                {
                    "status": res.status,
                    "optimized_sql": res.optimized_sql,
                    "proof_dag": [asdict(s) for s in res.proof_dag],
                    "rejected_rewrites": [asdict(r) for r in res.rejected_rewrites],
                    "certificate": asdict(res.certificate) if res.certificate else None,
                },
                is_error=blocked,
            )

        if name == "sqlcert_verify_certificate":
            if "certificate" in args and args["certificate"] is not None:
                ok, msg = verify_certificate(args["certificate"])
                return _make_tool_result(
                    "[VERIFIED]" if ok else "[BLOCKED]",
                    {
                        "verified": ok,
                        "attack_class": None if ok else "ATK-09",
                        "reason": msg,
                    },
                    is_error=not ok,
                )
            if "vectors_path" in args and "sha_path" in args:
                ok, exp, act = verify_golden_vectors_digest(
                    Path(str(args["vectors_path"])), Path(str(args["sha_path"]))
                )
                return _make_tool_result(
                    "[VERIFIED]" if ok else "[BLOCKED]",
                    {
                        "verified": ok,
                        "expected_sha256": exp,
                        "actual_sha256": act,
                        "attack_class": None if ok else "ATK-09",
                        "reason": (
                            "Golden vectors SHA-256 verified."
                            if ok
                            else "FAIL-CLOSED (ATK-09): golden_vectors.json SHA-256 mismatch."
                        ),
                    },
                    is_error=not ok,
                )
            return _make_tool_result(
                "[BLOCKED]",
                {
                    "verified": False,
                    "attack_class": "ATK-09",
                    "reason": "No certificate or golden vector paths provided (fail-closed).",
                },
                is_error=True,
            )

        if name == "sqlcert_execute_guarded":
            if self._conn is None:
                return _make_tool_result(
                    "[BLOCKED]",
                    {
                        "status": "NO_DATABASE",
                        "attack_class": "ATK-09",
                        "reason": "No sqlite3 connection attached to MCP server (fail-closed).",
                    },
                    is_error=True,
                )
            mode = str(args.get("mode", "block"))
            schema = self._resolve_schema(args)
            wrapped = wrap_connection(self._conn, schema=schema, mode=mode)
            sql = str(args["sql"])
            orig_sql = args.get("original_sql")
            cert = args.get("certificate")
            try:
                if orig_sql is not None or cert is not None:
                    cur = wrapped.execute_certified_rewrite(
                        str(orig_sql if orig_sql is not None else sql),
                        sql,
                        certificate=cert,
                    )
                else:
                    cur = wrapped.execute(sql)
                rows = [list(r) for r in cur.fetchall()]
                audit = wrapped.last_audit
                badge = (
                    "[REPAIRED]"
                    if audit is not None and audit.status == "REPAIRED"
                    else "[VERIFIED]"
                )
                return _make_tool_result(
                    badge,
                    {
                        "status": audit.status if audit else "VERIFIED",
                        "executed_sql": audit.executed_sql if audit else sql,
                        "row_count": len(rows),
                        "rows": rows,
                    },
                    is_error=False,
                )
            except SQLCertBlockedError as exc:
                return _make_tool_result(
                    "[BLOCKED]",
                    {
                        "status": "BLOCKED",
                        "code": exc.code,
                        "attack_class": exc.attack_class,
                        "reason": exc.reason,
                    },
                    is_error=True,
                )

        raise KeyError(f"Unknown MCP tool: {name}")

    def handle_request(self, request: dict[str, Any]) -> dict[str, Any]:
        """Handle a single JSON-RPC 2.0 MCP request dict and return a JSON-RPC 2.0 response."""
        req_id = request.get("id")
        method = request.get("method")
        params = request.get("params") or {}

        if method == "initialize":
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "protocolVersion": MCP_PROTOCOL_VERSION,
                    "capabilities": {"tools": {"listChanged": False}},
                    "serverInfo": {"name": "sqlcert-mcp", "version": "1.0.0"},
                },
            }

        if method == "tools/list":
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {"tools": list(TOOL_DEFINITIONS)},
            }

        if method == "tools/call":
            tool_name = str(params.get("name", ""))
            tool_args = params.get("arguments") or {}
            try:
                result = self._dispatch_tool(tool_name, tool_args)
                return {"jsonrpc": "2.0", "id": req_id, "result": result}
            except KeyError as exc:
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "error": {"code": -32601, "message": str(exc)},
                }
            except Exception as exc:
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": _make_tool_result(
                        "[BLOCKED]",
                        {
                            "status": "ERROR_FAIL_CLOSED",
                            "reason": f"Fail-closed exception: {exc}",
                        },
                        is_error=True,
                    ),
                }

        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": -32601, "message": f"Method not found: {method}"},
        }

    def serve_stdio(self) -> None:
        """Run line-delimited JSON-RPC 2.0 MCP loop on stdin/stdout."""
        for line in sys.stdin:
            text = line.strip()
            if not text:
                continue
            try:
                req = json.loads(text)
            except json.JSONDecodeError as exc:
                resp = {
                    "jsonrpc": "2.0",
                    "id": None,
                    "error": {"code": -32700, "message": f"Parse error: {exc}"},
                }
            else:
                resp = self.handle_request(req)
            sys.stdout.write(json.dumps(resp, ensure_ascii=True) + "\n")
            sys.stdout.flush()
