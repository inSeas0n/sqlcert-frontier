# `SQLCert` (`v1.0.0`) — Extended API, MCP Adapter & Full Reproduction

## SQL Equivalence, Contextual `EqSat-AI` & MCP JSON-RPC 2.0 Adapter

```python
import sqlcert

# Verify equivalence (or obtain a live sqlite3 counterexample):
eq = sqlcert.verify_equivalence(
    "SELECT DISTINCT o.id, o.amount FROM orders o",
    "SELECT o.id, o.amount FROM orders o",
    conn=raw_conn,
)
assert eq.equivalent is True
assert sqlcert.verify_certificate(eq.certificate)[0] is True

# Contextual EqSat-AI optimizer with SHA-256 ProofDAG:
opt = sqlcert.optimize_certified("SELECT DISTINCT o.id, o.amount FROM orders o", conn=raw_conn)
assert opt.optimized_sql == "SELECT o.id, o.amount FROM orders AS o"

# Zero-dependency MCP JSON-RPC 2.0 server for Text-to-SQL agents:
mcp = sqlcert.SQLCertMCPServer(conn=raw_conn)
resp = mcp.handle_request({
    "jsonrpc": "2.0",
    "id": 1,
    "method": "tools/call",
    "params": {
        "name": "sqlcert_guard_fanout",
        "arguments": {
            "sql": "SELECT SUM(o.amount) FROM orders o INNER JOIN lineitems li ON o.id = li.order_id",
            "auto_repair": True,
        },
    },
})
assert resp["result"]["structuredContent"]["badge"] == "[REPAIRED]"
```

## Full Reproducible Verification Commands (Sequential, Strictly `0 B` GPU)

```bash
export CUDA_VISIBLE_DEVICES=-1 HIPPO_TELEMETRY=0 CONNECTOME_DISABLE_LEDGER=1 PYTHONUTF8=1

# 1. Pure-Init Lean 4.37.0 tower, axiom audit & deterministic golden-vector emission (sequential)
lake -d lean build
lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/VerifyAxioms.lean
lake -d lean env lean -D warningAsError=true -D warn.sorry=true --run lean/EmitGoldenVectors.lean

# 2. Z3 symbolic verification (29/29 checks)
uv run python proofs/symbolic/verify_sqlcert_z3.py

# 3. Compile zero-dep C++20 native library (Linux g++ or Windows MSVC VS 2022)
mkdir -p artifacts/build
g++ -O2 -std=c++20 -shared -fPIC csrc/sqlcert_core.cpp -o artifacts/build/sqlcert_core.dll

# 4. Run all 3 benchmark cohorts -> artifacts/phase1_report.json
uv run python bench/run_all_cohorts.py

# 5. Full test suite, linter, and static typechecker
uv run python -m pytest -v
uv run ruff check .
uv run ty check .
```
