"""Unified Reproducible Entrypoint for SQLCert v1.0.0 Cohorts A, B, and C.

Writes deterministic `artifacts/phase1_report.json` under strict 0 B GPU isolation
(CUDA_VISIBLE_DEVICES='-1', confirming Ollama size_vram == 0 if reachable).
"""

from __future__ import annotations

import json
import os
import platform
import sqlite3
import sys
import urllib.request
from pathlib import Path
from typing import Any

# Allow running directly as `uv run python bench/run_all_cohorts.py`
REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench.cohort_a_equiv_and_parity import run_cohort_a  # noqa: E402
from bench.cohort_b_fanout_ledger_avx512 import run_cohort_b  # noqa: E402
from bench.cohort_c_redteam_12atk import run_cohort_c  # noqa: E402


def _check_ollama_vram_zero() -> dict[str, Any]:
    """Query localhost Ollama /api/ps with no proxy to confirm size_vram == 0."""
    try:
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        with opener.open("http://127.0.0.1:11434/api/ps", timeout=2.0) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        models = data.get("models", [])
        total_vram = sum(int(m.get("size_vram", 0)) for m in models)
        return {
            "ollama_reachable": True,
            "loaded_models": [m.get("name", "") for m in models],
            "total_size_vram_bytes": total_vram,
            "size_vram_zero": total_vram == 0,
        }
    except Exception:
        return {
            "ollama_reachable": False,
            "loaded_models": [],
            "total_size_vram_bytes": 0,
            "size_vram_zero": True,
        }


def run_all_cohorts(output_path: Path | None = None) -> dict[str, Any]:
    os.environ.setdefault("CUDA_VISIBLE_DEVICES", "-1")
    os.environ.setdefault("HIPPO_TELEMETRY", "0")
    os.environ.setdefault("CONNECTOME_DISABLE_LEDGER", "1")
    os.environ.setdefault("PYTHONUTF8", "1")

    gpu_receipt = {
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
        "ollama": _check_ollama_vram_zero(),
    }

    cohort_a = run_cohort_a()
    cohort_b = run_cohort_b()
    cohort_c = run_cohort_c()

    all_passed = bool(
        gpu_receipt["cuda_visible_devices"] == "-1"
        and gpu_receipt["ollama"]["size_vram_zero"]
        and cohort_a["all_passed"]
        and cohort_b["all_passed"]
        and cohort_c["all_passed"]
    )

    report: dict[str, Any] = {
        "schema_version": "sqlcert.phase1_report.v1",
        "sqlcert_version": "1.0.0",
        "all_passed": all_passed,
        "environment": {
            "python_version": platform.python_version(),
            "sqlite_version": sqlite3.sqlite_version,
            "platform": platform.platform(),
            "processor": platform.processor(),
        },
        "zero_gpu_receipt": gpu_receipt,
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
    }

    out = output_path or (REPO_ROOT / "artifacts" / "phase1_report.json")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2, ensure_ascii=True) + "\n", encoding="utf-8", newline="\n")
    return report


if __name__ == "__main__":
    rep = run_all_cohorts()
    print(
        f"SQLCert v1.0.0 All Cohorts: all_passed={rep['all_passed']} | "
        f"A(parity={rep['cohort_a']['four_way_parity']['passed_vectors']}/{rep['cohort_a']['four_way_parity']['total_vectors']}, "
        f"pairs={rep['cohort_a']['sqlution_verieql_pairs']['passed']}/{rep['cohort_a']['sqlution_verieql_pairs']['total']}) | "
        f"B(traps={rep['cohort_b']['graintraps']['traps_detected']}/{rep['cohort_b']['graintraps']['traps_total']}, "
        f"ledger_ro_ok={rep['cohort_b']['ledger_sqlite_readonly_audit']['passed']}, "
        f"avx512_speedup={rep['cohort_b']['avx512_benchmark']['avx512_vs_python_speedup']}x) | "
        f"C(redteam={rep['cohort_c']['blocked_count']}/{rep['cohort_c']['total_attacks']})"
    )
    raise SystemExit(0 if rep["all_passed"] else 1)
