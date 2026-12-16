"""Zero-Dep MCP JSON-RPC 2.0 Adapter & 12-Attack Cohort C Red-Team Suite Tests."""

from __future__ import annotations

import sqlite3

from bench.cohort_c_redteam_12atk import run_cohort_c
from sqlcert.mcp_adapter import SQLCertMCPServer


def test_mcp_protocol_lifecycle_and_error_handling() -> None:
    conn = sqlite3.connect(":memory:")
    conn.executescript(
        """
        CREATE TABLE orders (id INTEGER PRIMARY KEY, amount INTEGER NOT NULL);
        INSERT INTO orders VALUES (1, 50), (2, 75);
        """
    )
    try:
        srv = SQLCertMCPServer(conn=conn)

        init_resp = srv.handle_request({"jsonrpc": "2.0", "id": 1, "method": "initialize"})
        assert init_resp["result"]["serverInfo"]["name"] == "sqlcert-mcp"

        list_resp = srv.handle_request({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
        tool_names = {t["name"] for t in list_resp["result"]["tools"]}
        assert {
            "sqlcert_verify_equivalence",
            "sqlcert_guard_fanout",
            "sqlcert_optimize_certified",
            "sqlcert_verify_certificate",
            "sqlcert_execute_guarded",
        }.issubset(tool_names)

        exec_resp = srv.handle_request(
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "sqlcert_execute_guarded",
                    "arguments": {"sql": "SELECT SUM(o.amount) FROM orders o"},
                },
            }
        )
        assert exec_resp["result"]["isError"] is False
        assert exec_resp["result"]["structuredContent"]["badge"] == "[VERIFIED]"
        assert exec_resp["result"]["structuredContent"]["rows"] == [[125]]

        unk_method = srv.handle_request({"jsonrpc": "2.0", "id": 4, "method": "no/such"})
        assert unk_method["error"]["code"] == -32601

        unk_tool = srv.handle_request(
            {
                "jsonrpc": "2.0",
                "id": 5,
                "method": "tools/call",
                "params": {"name": "nonexistent_tool", "arguments": {}},
            }
        )
        assert unk_tool["error"]["code"] == -32601
    finally:
        conn.close()


def test_cohort_c_all_12_redteam_attacks_blocked() -> None:
    rep = run_cohort_c()
    assert rep["all_passed"] is True
    assert rep["blocked_count"] == 12
    assert rep["total_attacks"] == 12
    for atk in rep["attacks"]:
        assert atk["wrap_connection_blocked"] is True, f"{atk['attack_id']} not blocked on wrap_connection"
        assert atk["mcp_adapter_blocked"] is True, f"{atk['attack_id']} not blocked on MCP adapter"
