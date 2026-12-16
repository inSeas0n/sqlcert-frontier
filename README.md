# SQLCert `v1.0.0`

**Proof-Carrying U-Expression SQL Equivalence, Grain-Aware Fan-Out Guard & Verified Rewrite Compiler**

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init%20(80%20thms%2C%200%20choice)-2563EB.svg)](lean/)
[![Z3 Symbolic](https://img.shields.io/badge/Z3-29%2F29%20SAT%2FUNSAT-16A34A.svg)](proofs/symbolic/verify_sqlcert_z3.py)
[![4-Way Parity](https://img.shields.io/badge/4--Way%20Parity-35%2F35%20Bit--Exact-0D9488.svg)](src/sqlcert/verify.py)
[![Red-Team](https://img.shields.io/badge/Red--Team-12%2F12%20Fail--Closed-DC2626.svg)](bench/cohort_c_redteam_12atk.py)
[![License: MIT / CC0-1.0](https://img.shields.io/badge/License-MIT%20(code)%20%2F%20CC0--1.0%20(proofs)-6B7280.svg)](LICENSE)

`SQLCert` unifies **Bag-Semiring U-Expression SQL Equivalence** (`SQLution`, arXiv:2611.28516), **Grain-Aware Join Fan-Out Algebra & Certified Repair** (`GrainTraps` / `BIRD-FanOut`, arXiv:2611.29009), and **Contextual Equality Saturation as Abstract Interpretation** (`EqSat-AI`, arXiv:2612.00698) under a **Pure-`Init` Lean `4.37.0` proof kernel** (`0` Mathlib, `0` `sorryAx`, `0` `Classical.choice`, `0` `native_decide`), a **zero-dependency C++20/AVX-512F native engine**, and a **1-line drop-in `sqlite3` / MCP middleware**.

---

## Verified Key Metrics (`v1.0.0`, Strictly `0 B` GPU)

| Verification Pillar | Result | Evidence |
| :--- | :---: | :--- |
| **Pure-`Init` Lean `4.37.0` Proof Tower** | **`80 / 80` theorems** (`0` `sorryAx`, `0` `Classical.choice`, `0` Mathlib) | [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Lean Failing Negative Controls** | **`10 / 10` kernel elaboration failures (`rc = 1`)** | [`lean/neg/`](lean/neg/) |
| **Z3 Symbolic Solver Laws (`SC1`–`SC8`, `BUG1`–`BUG5`)** | **`29 / 29` PASS** (`SAT` anti-vacuity + `UNSAT` negation) | [`proofs/symbolic/verify_sqlcert_z3.py`](proofs/symbolic/verify_sqlcert_z3.py) |
| **Cohort A — 4-Way Semantic-Fidelity Parity** | **`35 / 35` (`100%`) bit-exact** (`Lean 4.37.0` ↔ `C++20/AVX-512F` ↔ `Python` ↔ live `sqlite3`) | [`artifacts/golden_vectors.json`](artifacts/golden_vectors.json) |
| **Cohort A — SQLution / VeriEQL Equivalence Suite** | **`24 / 24` PASS** (`12` proved equivalent + `12` live `sqlite3` counterexamples) | [`bench/cohort_a_equiv_and_parity.py`](bench/cohort_a_equiv_and_parity.py) |
| **Cohort B — GrainTraps Fan-Out Guard & Auto-Repair** | **`7 / 7` (`100%`) detected · `0.0%` post-repair distortion · `3 / 3` safe controls (`0` FP)** | [`bench/cohort_b_fanout_ledger_avx512.py`](bench/cohort_b_fanout_ledger_avx512.py) |
| **Cohort B — Read-Only Temp-Copy Live SQLite Audit** | **`5.0×` fan-out caught & repaired (`0.0%` distortion) · `0` host writes confirmed** | [`artifacts/phase1_report.json`](artifacts/phase1_report.json) |
| **Cohort B — C++20/AVX-512F Native Batch Engine** | **`219.26×` vs. Python (`2.09×` vs. scalar C++20) · `0.1348 ms` / `1.94 B rows/s` (`0`-bit drift)** | [`csrc/sqlcert_core.cpp`](csrc/sqlcert_core.cpp) |
| **Cohort C — 12-Attack Adversarial Red-Team Matrix** | **`12 / 12` fail-closed** across BOTH `wrap_connection` AND MCP JSON-RPC adapter | [`bench/cohort_c_redteam_12atk.py`](bench/cohort_c_redteam_12atk.py) |

---

## Architecture & Mathematical Core

Every SQL relation $R$ denotes a finite-support multiplicity function $`R : \mathrm{Tuple} \to \mathbb{N}`$ over Kleene 3-valued logic ($`\mathsf{False} = 0, \mathsf{True} = 1, \mathsf{Unknown} = 2`$) with Iverson indicator $`[p(t)]_{\mathrm{3VL}} \in \{0, 1\}`$ and set-squash operator $`\|n\| = \mathbf{1}_{n > 0}`$:

1. **Exact Grain Preservation (`SC1`) & Fan-Out Lower Bound (`BUG1`):** Joining measure relation $R$ with dimension relation $S$ on key $j$ yields per-key join multiplicity $`\mu_S(k) = \sum_{t_S} S(t_S) \cdot [t_S.j = k]_{\mathrm{3VL}}`$ and $`\mathrm{SUM}_m(R \bowtie_j S) = \sum_{t_R} R(t_R)\,\mu_S(t_R.j)\,m(t_R)`$. Any active key with $`\mu_S(k) \ge 2`$ inflates `SUM` by at least $`(\mu_S(k) - 1)\,m(t_R)`$.
2. **Certified Semi-Join / Pre-Aggregation Squash Repair (`SC2`):** Rewriting a fan-out join to `EXISTS` semi-join or `GROUP BY` pre-aggregation replaces $`\mu_S(k)`$ with $`\|\mu_S(k)\| \in \{0, 1\}`$, proving $`\mathrm{SUM}_m`$ restoration to exact **`0.0%` post-repair distortion** unconditionally for `LEFT JOIN` and on all covered keys for `INNER JOIN`.
3. **Kleene 3VL Join & Subquery Soundness (`SC3`, `BUG2`, `BUG3`):** Strict `WHERE` predicates on the nullable side of a `LEFT JOIN` silently drop unmatched rows (`BUG2`); `x NOT IN (SELECT y FROM S)` equals `NOT EXISTS` if and only if both `x` and `S.y` are provably `NOT NULL` (`BUG3`); `NULL = NULL` equi-joins evaluate to `UNKNOWN` (`0` matches).
4. **Superkey `DISTINCT` Elimination (`SC4`, `BUG4`) & Exact `(SUM, COUNT)` Decomposition (`SC5`, `BUG5`):** `DISTINCT` is dropped only when abstract-domain superkey uniqueness guarantees $`R(t) \le 1`$; partitioned averages decompose via $`(\sum_p S_p) / (\sum_p n_p)`$ rather than unweighted `AVG(AVG_p)`; `ORDER BY k LIMIT m` equivalence enforces unique tie-breaking keys.
5. **4-Way Semantic-Fidelity Guard (`SCI = ∞` Closure, arXiv:2610.08144):** `EmitGoldenVectors.lean` emits `35` deterministic golden vectors + SHA-256 across all 10 semantic domains, verified bit-for-bit across Lean `4.37.0`, the compiled C++20/AVX-512F DLL, the Pure-Python mirror, and live in-memory `sqlite3`.

---

## Pure-`Init` Lean `4.37.0` Proof Tower (`lean/`)

| Module | Formal Scope | Theorems | Axioms |
| :--- | :--- | :---: | :---: |
| [`lean/UExprCore.lean`](lean/UExprCore.lean) | Bag-semiring U-expressions, `ind`, `squash`, Kleene 3VL `Val3`, De Morgan, `DISTINCT` idempotence & `SC4` | `31` | Constructive (`0` `Classical.choice`) |
| [`lean/GrainFanoutAlgebra.lean`](lean/GrainFanoutAlgebra.lean) | `GrainUnique`, `joinMult`, `SC1` exact preservation, `BUG1` inflation bound, `SC2` semi-join/pre-agg squash, 2-hop transitive fan-out | `11` | Constructive (`0` `Classical.choice`) |
| [`lean/NullAndJoinRewrites.lean`](lean/NullAndJoinRewrites.lean) | `INNER` vs `LEFT JOIN`, `SC3` NULL-preserving pushdown (`BUG2`), `NOT IN` vs `NOT EXISTS` (`BUG3`), `COUNT(*)` vs `COUNT(col)`, `NULL = NULL` rejection | `12` | Constructive (`0` `Classical.choice`) |
| [`lean/EqSatAIAndAggOrder.lean`](lean/EqSatAIAndAggOrder.lean) | Contextual `EqSat-AI` `RewriteTrace` invariant preservation, `SC5` exact `(SUM, COUNT)` decomposition (`BUG5`), `ORDER BY ... LIMIT` unique tie-breaker | `14` | Constructive (`0` `Classical.choice`) |
| [`lean/InhabitationAndRefinement.lean`](lean/InhabitationAndRefinement.lean) | Non-vacuity inhabitation witnesses + executable finite-relation oracle shared with `EmitGoldenVectors.lean` | `12` | Constructive (`0` `Classical.choice`) |
| [`lean/neg/neg_01..neg_10.lean`](lean/neg/) | `10` negative controls asserting false statements (`BUG1`–`BUG5`, nullable `COUNT`, `NULL=NULL`, ambiguous `LIMIT`, unsound `EqSat`, 2-hop) | `10 / 10` | All fail strictly on kernel elaboration (`rc = 1`) |

---

## Quickstart

### 1. Drop-In `sqlite3` Fail-Closed Middleware

```python
import sqlite3
import sqlcert

raw_conn = sqlite3.connect(":memory:")
raw_conn.executescript("""
    CREATE TABLE orders (id INTEGER PRIMARY KEY, amount INTEGER NOT NULL);
    CREATE TABLE lineitems (id INTEGER PRIMARY KEY, order_id INTEGER NOT NULL, qty INTEGER NOT NULL);
    INSERT INTO orders VALUES (1, 100), (2, 200);
    INSERT INTO lineitems VALUES (1, 1, 1), (2, 1, 1), (3, 1, 1), (4, 2, 1);
""")

# Block mode fails closed on 1-to-many SUM fan-out (ATK-01 / BUG1):
blocked_conn = sqlcert.wrap_connection(raw_conn, mode="block")
# blocked_conn.execute("SELECT SUM(o.amount) FROM orders o INNER JOIN lineitems li ON o.id = li.order_id")
# -> raises sqlcert.SQLCertBlockedError (attack_class="ATK-01")

# Repair mode automatically applies Lean-proved SC2 semi-join squash -> exact 300 (0.0% distortion):
repaired_conn = sqlcert.wrap_connection(raw_conn, mode="repair")
total = repaired_conn.execute(
    "SELECT SUM(o.amount) FROM orders o INNER JOIN lineitems li ON o.id = li.order_id"
).fetchone()[0]
assert total == 300
```

### 2. SQL Equivalence, Contextual `EqSat-AI` & MCP JSON-RPC Adapter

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

---

## Reproducible Verification Commands (Sequential, Strictly `0 B` GPU)

```powershell
$env:CUDA_VISIBLE_DEVICES = '-1'
$env:HIPPO_TELEMETRY = '0'
$env:CONNECTOME_DISABLE_LEDGER = '1'
$env:PYTHONUTF8 = '1'

# 1. Pure-Init Lean 4.37.0 tower, axiom audit & deterministic golden-vector emission (run sequentially)
Push-Location lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
Pop-Location

# 2. Z3 symbolic verification (29/29 checks)
uv run python proofs/symbolic/verify_sqlcert_z3.py

# 3. Compile zero-dep C++20/AVX-512F native DLL (Windows MSVC VS 2022 BuildTools)
cmd /c '"C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul && cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /EHsc /MT /LD /W3 csrc\sqlcert_core.cpp /Fo:artifacts\build\sqlcert_core.obj /Fe:artifacts\build\sqlcert_core.dll'

# 4. Run all 3 benchmark cohorts -> artifacts/phase1_report.json
uv run python bench/run_all_cohorts.py

# 5. Full test suite, linter, and static typechecker
uv run python -m pytest -v
uv run ruff check .
uv run ty check .
```

---

## Licensing, Attribution & Disclaimer

- **Code (`src/`, `csrc/`, `bench/`, `tests/`, `proofs/symbolic/`):** MIT License ([`LICENSE`](LICENSE)).
- **Formal Proofs & Golden Vectors (`lean/`, `artifacts/golden_vectors.json`, `artifacts/golden_vectors.sha256`):** CC0-1.0 Universal Public Domain Dedication ([`LICENSE-DATA-CC0`](LICENSE-DATA-CC0)).
- **Author:** **Jordan D. Endres** (Independent Researcher · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com) · [`@inSeas0n`](https://github.com/inSeas0n)).
- **AI Assistance & Verification Disclosure:** Developed with assistance from **Gemini 4 Neon xHigh**; all Lean `4.37.0` proofs, Z3 symbolic laws, C++20/AVX-512F kernels, 4-way differential golden-vector checks, and live `sqlite3` test suites are machine-verified end-to-end.

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
