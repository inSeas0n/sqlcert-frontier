"""4-Way Semantic-Fidelity Parity & C++20/AVX-512F Masked Tail Bit-Exactness Tests."""

from __future__ import annotations

import ctypes
import shutil
from pathlib import Path

import pytest

from sqlcert.native_bridge import (
    SqlCertFanoutResult,
    get_native_lib,
    native_has_avx512f,
    native_sha256_hex,
)
from sqlcert.uexpr import eval_grain_batch_python
from sqlcert.verify import (
    DEFAULT_GOLDEN_SHA256_PATH,
    DEFAULT_GOLDEN_VECTORS_PATH,
    verify_four_way_golden_vectors,
    verify_golden_vectors_digest,
)


def test_four_way_golden_vector_parity_100_percent() -> None:
    report = verify_four_way_golden_vectors()
    assert report.digest_verified is True
    assert report.total_vectors == 35
    assert report.passed_vectors == 35
    assert report.failed_vectors == 0
    assert report.all_passed is True


def test_tampered_golden_vectors_fails_closed(tmp_path: Path) -> None:
    gv_copy = tmp_path / "golden_vectors.json"
    sha_copy = tmp_path / "golden_vectors.sha256"
    shutil.copy2(DEFAULT_GOLDEN_VECTORS_PATH, gv_copy)
    shutil.copy2(DEFAULT_GOLDEN_SHA256_PATH, sha_copy)
    raw = gv_copy.read_bytes()
    gv_copy.write_bytes(raw.replace(b"GV-01", b"GV-99", 1))

    ok, _, _ = verify_golden_vectors_digest(gv_copy, sha_copy)
    assert ok is False

    rep = verify_four_way_golden_vectors(gv_copy, sha_copy)
    assert rep.all_passed is False
    assert rep.digest_verified is False
    assert "ATK-09" in rep.error


@pytest.mark.parametrize("n", [0, 1, 7, 8, 9, 15, 16, 17, 63, 64, 65, 513])
def test_avx512_vs_cpp_scalar_vs_python_tail_exactness(n: int) -> None:
    lib = get_native_lib()
    f_mult = [0 if i % 11 == 0 else (1 + (i % 3)) for i in range(n)]
    f_meas = [(i * 37 + 13) % 500 for i in range(n)]
    j_mult = [0 if i % 5 == 0 else (1 if i % 3 else (2 + (i % 4))) for i in range(n)]

    c_fm = (ctypes.c_uint64 * max(n, 1))(*f_mult) if n else (ctypes.c_uint64 * 1)(0)
    c_me = (ctypes.c_uint64 * max(n, 1))(*f_meas) if n else (ctypes.c_uint64 * 1)(0)
    c_jm = (ctypes.c_uint64 * max(n, 1))(*j_mult) if n else (ctypes.c_uint64 * 1)(0)

    r_avx = SqlCertFanoutResult()
    r_sca = SqlCertFanoutResult()
    assert lib.sqlcert_eval_grain_batch_u64(c_fm, c_me, c_jm, n, 0, ctypes.byref(r_avx)) == 0
    assert lib.sqlcert_eval_grain_batch_u64(c_fm, c_me, c_jm, n, 1, ctypes.byref(r_sca)) == 0

    py = eval_grain_batch_python(f_mult, f_meas, j_mult)
    for fld in (
        "base_sum",
        "inner_join_sum",
        "left_join_sum",
        "semijoin_sum",
        "left_preagg_sum",
        "max_join_mult",
        "fanout_rows",
        "fanout_detected",
    ):
        assert getattr(r_avx, fld) == getattr(r_sca, fld) == py[fld], f"Mismatch on {fld} for n={n}"

    if n > 0 and native_has_avx512f():
        assert r_avx.used_avx512 == 1
    assert r_sca.used_avx512 == 0


def test_native_sha256_nist_vectors() -> None:
    # FIPS 180-4 empty string and "abc" known-answer tests
    assert native_sha256_hex(b"") == (
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    )
    assert native_sha256_hex(b"abc") == (
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    )
