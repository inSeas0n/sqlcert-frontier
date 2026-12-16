"""Phase-0 Pure-Init Lean 4.37.0 Proof Tower, Axiom Audit, Golden Vector & Negative Controls Test.

Runs sequentially (no parallel race against .olean artifacts):
  1. lake build (with -DwarningAsError=true -Dwarn.sorry=true -Dlinter.unusedSimpArgs=true -Dlinter.unusedVariables=true)
  2. VerifyAxioms.lean (0 sorryAx, 0 Classical.choice, 0 ofReduceBool, 0 trustCompiler)
  3. EmitGoldenVectors.lean -> deterministic golden_vectors.json + .sha256 match
  4. 10/10 lean/neg/*.lean controls fail strictly on kernel elaboration (rc = 1)
"""

from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"
NEG_DIR = LEAN_DIR / "neg"


def _resolve_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan_bin = Path.home() / ".elan" / "bin"
    for candidate in ("lake.exe", "lake"):
        p = elan_bin / candidate
        if p.exists():
            return str(p)
    pytest.skip("lake toolchain binary not installed on PATH or ~/.elan/bin")


def _clean_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def test_lean_tower_axioms_golden_vectors_and_negatives() -> None:
    lake = _resolve_lake()
    env = _clean_env()

    # 1. Sequential lake build
    p_build = subprocess.run(
        [lake, "build"],
        cwd=str(LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_build.returncode == 0, f"lake build failed:\n{p_build.stdout}\n{p_build.stderr}"

    # 2. Axiom audit (must confirm 0 forbidden axioms including 0 Classical.choice)
    p_ax = subprocess.run(
        [
            lake,
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "VerifyAxioms.lean",
        ],
        cwd=str(LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_ax.returncode == 0, f"VerifyAxioms.lean failed:\n{p_ax.stdout}\n{p_ax.stderr}"
    combined_ax = p_ax.stdout + "\n" + p_ax.stderr
    for forbidden in ("sorryAx", "Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler"):
        assert forbidden not in combined_ax, f"Forbidden axiom {forbidden} found in VerifyAxioms output"

    # 3. EmitGoldenVectors.lean deterministic emission & SHA-256 verification
    p_emit = subprocess.run(
        [
            lake,
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "--run",
            "EmitGoldenVectors.lean",
        ],
        cwd=str(LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_emit.returncode == 0, f"EmitGoldenVectors.lean failed:\n{p_emit.stdout}\n{p_emit.stderr}"

    gv_json = REPO_ROOT / "artifacts" / "golden_vectors.json"
    gv_sha = REPO_ROOT / "artifacts" / "golden_vectors.sha256"
    assert gv_json.exists() and gv_sha.exists()
    actual_sha = hashlib.sha256(gv_json.read_bytes()).hexdigest().lower()
    expected_sha = gv_sha.read_text(encoding="utf-8").strip().split()[0].lower()
    assert actual_sha == expected_sha

    # 4. 10/10 failing negative controls (must fail strictly on kernel elaboration, rc = 1)
    neg_files = sorted(NEG_DIR.glob("neg_*.lean"))
    assert len(neg_files) == 10, f"Expected 10 negative controls, found {len(neg_files)}"
    for nf in neg_files:
        p_neg = subprocess.run(
            [lake, "env", "lean", str(nf)],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        out = p_neg.stdout + "\n" + p_neg.stderr
        assert p_neg.returncode == 1, f"{nf.name} unexpectedly exited rc={p_neg.returncode}:\n{out}"
        assert "unknown module prefix" not in out
        assert "expected token" not in out
        assert "unexpected token" not in out
