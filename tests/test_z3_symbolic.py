"""Standalone Z3 Symbolic Solver-Law Verification Suite (SC1-SC5, BUG1-BUG5, SC6-SC8)."""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
Z3_SCRIPT = REPO_ROOT / "proofs" / "symbolic" / "verify_sqlcert_z3.py"


def test_verify_sqlcert_z3_suite_passes() -> None:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["PYTHONUTF8"] = "1"
    proc = subprocess.run(
        [sys.executable, str(Z3_SCRIPT)],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"verify_sqlcert_z3.py failed:\n{proc.stdout}\n{proc.stderr}"
    assert "29/29" in proc.stdout or "PASS" in proc.stdout
