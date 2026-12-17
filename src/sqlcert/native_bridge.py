"""ctypes bridge and VS 2022 BuildTools MSVC builder for csrc/sqlcert_core.dll.

Follows windows-native-simd-cuda.md:
  - Module-level cached DLL handle (avoids per-call Path.resolve() ~300 us overhead)
  - Explicit .argtypes and .restype on every exported C-ABI symbol
  - Zero-dependency MSVC /O2 /arch:AVX512 /fp:precise /std:c++20 /EHsc /MT /LD build
"""

from __future__ import annotations

import ctypes
import os
import shutil
import subprocess
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_DLL_PATH = REPO_ROOT / "artifacts" / "build" / "sqlcert_core.dll"
CSRC_PATH = REPO_ROOT / "csrc" / "sqlcert_core.cpp"
VCVARS64_PATH = Path(
    r"C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat"
)


class SqlCertBagDistinctResult(ctypes.Structure):
    _fields_ = [
        ("raw_card", ctypes.c_uint64),
        ("distinct_card", ctypes.c_uint64),
        ("double_distinct_card", ctypes.c_uint64),
        ("distinct_elim_exact", ctypes.c_int32),
        ("_pad", ctypes.c_int32),
    ]


class SqlCertFanoutResult(ctypes.Structure):
    _fields_ = [
        ("base_sum", ctypes.c_uint64),
        ("inner_join_sum", ctypes.c_uint64),
        ("left_join_sum", ctypes.c_uint64),
        ("semijoin_sum", ctypes.c_uint64),
        ("left_preagg_sum", ctypes.c_uint64),
        ("max_join_mult", ctypes.c_uint64),
        ("fanout_rows", ctypes.c_uint64),
        ("fanout_detected", ctypes.c_int32),
        ("used_avx512", ctypes.c_int32),
    ]


class SqlCertTwoHopResult(ctypes.Structure):
    _fields_ = [
        ("base_sum", ctypes.c_uint64),
        ("hop1_sum", ctypes.c_uint64),
        ("hop2_sum", ctypes.c_uint64),
        ("fanout_detected", ctypes.c_int32),
        ("_pad", ctypes.c_int32),
    ]


class SqlCertLeftPushdownResult(ctypes.Structure):
    _fields_ = [
        ("where_count", ctypes.c_uint64),
        ("on_push_count", ctypes.c_uint64),
        ("pushdown_exact", ctypes.c_int32),
        ("_pad", ctypes.c_int32),
    ]


class SqlCertNotInResult(ctypes.Structure):
    _fields_ = [
        ("not_in_tag", ctypes.c_int32),
        ("not_in_ind3", ctypes.c_int32),
        ("not_exists_tag", ctypes.c_int32),
        ("not_exists_ind3", ctypes.c_int32),
        ("ind3_equal", ctypes.c_int32),
        ("_pad", ctypes.c_int32),
    ]


class SqlCertCountResult(ctypes.Structure):
    _fields_ = [
        ("count_star", ctypes.c_uint64),
        ("count_col", ctypes.c_uint64),
        ("counts_equal", ctypes.c_int32),
        ("_pad", ctypes.c_int32),
    ]


class SqlCertAvgDecompResult(ctypes.Structure):
    _fields_ = [
        ("true_cross", ctypes.c_int64),
        ("avg_of_avg_cross", ctypes.c_int64),
        ("avg_of_avg_exact", ctypes.c_int32),
        ("_pad", ctypes.c_int32),
    ]


_DEFAULT_LIB: ctypes.CDLL | None = None


def _bind_signatures(lib: ctypes.CDLL) -> ctypes.CDLL:
    u8_p = ctypes.POINTER(ctypes.c_uint8)
    i32_p = ctypes.POINTER(ctypes.c_int32)
    i64_p = ctypes.POINTER(ctypes.c_int64)
    u64_p = ctypes.POINTER(ctypes.c_uint64)
    sz_p = ctypes.POINTER(ctypes.c_size_t)

    lib.sqlcert_has_avx512f.argtypes = []
    lib.sqlcert_has_avx512f.restype = ctypes.c_int32

    lib.sqlcert_val3_eq_i64.argtypes = [
        ctypes.c_int32,
        ctypes.c_int64,
        ctypes.c_int32,
        ctypes.c_int64,
    ]
    lib.sqlcert_val3_eq_i64.restype = ctypes.c_int32

    lib.sqlcert_val3_not.argtypes = [ctypes.c_int32]
    lib.sqlcert_val3_not.restype = ctypes.c_int32

    lib.sqlcert_val3_and.argtypes = [ctypes.c_int32, ctypes.c_int32]
    lib.sqlcert_val3_and.restype = ctypes.c_int32

    lib.sqlcert_val3_or.argtypes = [ctypes.c_int32, ctypes.c_int32]
    lib.sqlcert_val3_or.restype = ctypes.c_int32

    lib.sqlcert_val3_ind3.argtypes = [ctypes.c_int32]
    lib.sqlcert_val3_ind3.restype = ctypes.c_int32

    lib.sqlcert_val3_and_batch.argtypes = [i32_p, i32_p, i32_p, ctypes.c_size_t]
    lib.sqlcert_val3_and_batch.restype = ctypes.c_int32

    lib.sqlcert_val3_or_batch.argtypes = [i32_p, i32_p, i32_p, ctypes.c_size_t]
    lib.sqlcert_val3_or_batch.restype = ctypes.c_int32

    lib.sqlcert_val3_eq_i64_batch.argtypes = [
        u8_p,
        i64_p,
        u8_p,
        i64_p,
        i32_p,
        ctypes.c_size_t,
    ]
    lib.sqlcert_val3_eq_i64_batch.restype = ctypes.c_int32

    lib.sqlcert_eval_bag_distinct_u64.argtypes = [
        u64_p,
        ctypes.c_size_t,
        ctypes.POINTER(SqlCertBagDistinctResult),
    ]
    lib.sqlcert_eval_bag_distinct_u64.restype = ctypes.c_int32

    lib.sqlcert_eval_grain_batch_u64.argtypes = [
        u64_p,
        u64_p,
        u64_p,
        ctypes.c_size_t,
        ctypes.c_int32,
        ctypes.POINTER(SqlCertFanoutResult),
    ]
    lib.sqlcert_eval_grain_batch_u64.restype = ctypes.c_int32

    lib.sqlcert_eval_join_fanout_i64.argtypes = [
        u8_p,
        i64_p,
        u64_p,
        u64_p,
        ctypes.c_size_t,
        u8_p,
        i64_p,
        u64_p,
        ctypes.c_size_t,
        ctypes.POINTER(SqlCertFanoutResult),
    ]
    lib.sqlcert_eval_join_fanout_i64.restype = ctypes.c_int32

    lib.sqlcert_eval_two_hop_fanout_i64.argtypes = [
        u8_p,
        i64_p,
        u64_p,
        u64_p,
        ctypes.c_size_t,
        u8_p,
        i64_p,
        u8_p,
        i64_p,
        u64_p,
        ctypes.c_size_t,
        u8_p,
        i64_p,
        u64_p,
        ctypes.c_size_t,
        ctypes.POINTER(SqlCertTwoHopResult),
    ]
    lib.sqlcert_eval_two_hop_fanout_i64.restype = ctypes.c_int32

    lib.sqlcert_eval_left_pushdown.argtypes = [
        ctypes.c_int32,
        i64_p,
        ctypes.c_size_t,
        ctypes.c_int32,
        ctypes.c_int64,
        ctypes.POINTER(SqlCertLeftPushdownResult),
    ]
    lib.sqlcert_eval_left_pushdown.restype = ctypes.c_int32

    lib.sqlcert_eval_not_in_vs_not_exists.argtypes = [
        ctypes.c_int32,
        ctypes.c_int64,
        u8_p,
        i64_p,
        ctypes.c_size_t,
        ctypes.POINTER(SqlCertNotInResult),
    ]
    lib.sqlcert_eval_not_in_vs_not_exists.restype = ctypes.c_int32

    lib.sqlcert_eval_count_star_vs_col.argtypes = [
        u8_p,
        ctypes.c_size_t,
        ctypes.POINTER(SqlCertCountResult),
    ]
    lib.sqlcert_eval_count_star_vs_col.restype = ctypes.c_int32

    lib.sqlcert_eval_avg_decomp_i64.argtypes = [
        ctypes.c_int64,
        ctypes.c_int64,
        ctypes.c_int64,
        ctypes.c_int64,
        ctypes.POINTER(SqlCertAvgDecompResult),
    ]
    lib.sqlcert_eval_avg_decomp_i64.restype = ctypes.c_int32

    lib.sqlcert_eval_order_limit_u64.argtypes = [
        u64_p,
        u64_p,
        ctypes.c_size_t,
        ctypes.c_size_t,
        u64_p,
        u64_p,
        sz_p,
        i32_p,
    ]
    lib.sqlcert_eval_order_limit_u64.restype = ctypes.c_int32

    lib.sqlcert_sha256_hex.argtypes = [
        ctypes.c_char_p,
        ctypes.c_size_t,
        ctypes.c_char_p,
    ]
    lib.sqlcert_sha256_hex.restype = ctypes.c_int32

    return lib


def build_native_dll(dll_path: Path = DEFAULT_DLL_PATH) -> Path:
    """Compile csrc/sqlcert_core.cpp into a zero-dep C++20 shared library (MSVC or g++)."""
    dll_path.parent.mkdir(parents=True, exist_ok=True)
    if os.name != "nt":
        compiler = shutil.which("g++") or shutil.which("clang++")
        if not compiler:
            raise RuntimeError("No C++20 compiler found (g++/clang++)")
        proc = subprocess.run(
            [compiler, "-O2", "-std=c++20", "-shared", "-fPIC", str(CSRC_PATH), "-o", str(dll_path)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"POSIX C++20 build failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
            )
        return dll_path
    obj_path = dll_path.with_suffix(".obj")
    bat_path = dll_path.parent / "_build_sqlcert.bat"
    bat_content = (
        f'@echo off\r\ncall "{VCVARS64_PATH}" >nul\r\n'
        f'cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /EHsc /MT /LD /W3 '
        f'"{CSRC_PATH}" /Fo:"{obj_path}" /Fe:"{dll_path}"\r\n'
    )
    bat_path.write_text(bat_content, encoding="utf-8")
    try:
        proc = subprocess.run(
            ["cmd", "/c", str(bat_path)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"MSVC build failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
            )
    finally:
        bat_path.unlink(missing_ok=True)
    return dll_path


def get_native_lib(dll_path: Path | None = None) -> ctypes.CDLL:
    """Return cached bound ctypes.CDLL handle (building automatically if missing)."""
    global _DEFAULT_LIB
    if dll_path is None:
        if _DEFAULT_LIB is not None:
            return _DEFAULT_LIB
        if not DEFAULT_DLL_PATH.exists():
            build_native_dll(DEFAULT_DLL_PATH)
        _DEFAULT_LIB = _bind_signatures(ctypes.CDLL(str(DEFAULT_DLL_PATH)))
        return _DEFAULT_LIB
    if not dll_path.exists():
        build_native_dll(dll_path)
    return _bind_signatures(ctypes.CDLL(str(dll_path)))


def native_has_avx512f() -> bool:
    return bool(get_native_lib().sqlcert_has_avx512f())


def native_sha256_hex(data: bytes) -> str:
    lib = get_native_lib()
    out = ctypes.create_string_buffer(65)
    rc = lib.sqlcert_sha256_hex(data, len(data), out)
    if rc != 0:
        raise RuntimeError(f"sqlcert_sha256_hex failed with rc={rc}")
    return out.value.decode("ascii")


def native_eval_val3_eq(a: int | None, b: int | None) -> dict[str, int]:
    lib = get_native_lib()
    tag = int(
        lib.sqlcert_val3_eq_i64(
            1 if a is None else 0,
            0 if a is None else int(a),
            1 if b is None else 0,
            0 if b is None else int(b),
        )
    )
    neg = int(lib.sqlcert_val3_not(tag))
    return {
        "eq_tag": tag,
        "ind3": int(lib.sqlcert_val3_ind3(tag)),
        "not_tag": neg,
        "not_ind3": int(lib.sqlcert_val3_ind3(neg)),
    }


def native_eval_val3_logic(a_tag: int, b_tag: int) -> dict[str, int]:
    lib = get_native_lib()
    a_arr = (ctypes.c_int32 * 1)(a_tag)
    b_arr = (ctypes.c_int32 * 1)(b_tag)
    out_and = (ctypes.c_int32 * 1)(0)
    out_or = (ctypes.c_int32 * 1)(0)
    assert lib.sqlcert_val3_and_batch(a_arr, b_arr, out_and, 1) == 0
    assert lib.sqlcert_val3_or_batch(a_arr, b_arr, out_or, 1) == 0
    and_t = int(out_and[0])
    or_t = int(out_or[0])
    return {
        "and_tag": and_t,
        "and_ind3": int(lib.sqlcert_val3_ind3(and_t)),
        "or_tag": or_t,
        "or_ind3": int(lib.sqlcert_val3_ind3(or_t)),
    }


def native_eval_bag_distinct(mults: list[int]) -> dict[str, Any]:
    lib = get_native_lib()
    n = len(mults)
    arr = (ctypes.c_uint64 * max(n, 1))(*mults) if n else (ctypes.c_uint64 * 1)(0)
    res = SqlCertBagDistinctResult()
    rc = lib.sqlcert_eval_bag_distinct_u64(arr, n, ctypes.byref(res))
    if rc != 0:
        raise RuntimeError(f"sqlcert_eval_bag_distinct_u64 rc={rc}")
    return {
        "raw_card": int(res.raw_card),
        "distinct_card": int(res.distinct_card),
        "double_distinct_card": int(res.double_distinct_card),
        "distinct_elim_exact": bool(res.distinct_elim_exact),
    }


def native_eval_join_fanout(
    facts: list[dict[str, Any]], dims: list[dict[str, Any]]
) -> dict[str, Any]:
    lib = get_native_lib()
    nf = len(facts)
    nd = len(dims)
    f_null = (ctypes.c_uint8 * max(nf, 1))(*(1 if f["join_key"] is None else 0 for f in facts)) if nf else (ctypes.c_uint8 * 1)(0)
    f_keys = (ctypes.c_int64 * max(nf, 1))(*(0 if f["join_key"] is None else int(f["join_key"]) for f in facts)) if nf else (ctypes.c_int64 * 1)(0)
    f_mult = (ctypes.c_uint64 * max(nf, 1))(*(int(f["mult"]) for f in facts)) if nf else (ctypes.c_uint64 * 1)(0)
    f_meas = (ctypes.c_uint64 * max(nf, 1))(*(int(f["measure"]) for f in facts)) if nf else (ctypes.c_uint64 * 1)(0)

    d_null = (ctypes.c_uint8 * max(nd, 1))(*(1 if d["join_key"] is None else 0 for d in dims)) if nd else (ctypes.c_uint8 * 1)(0)
    d_keys = (ctypes.c_int64 * max(nd, 1))(*(0 if d["join_key"] is None else int(d["join_key"]) for d in dims)) if nd else (ctypes.c_int64 * 1)(0)
    d_mult = (ctypes.c_uint64 * max(nd, 1))(*(int(d["mult"]) for d in dims)) if nd else (ctypes.c_uint64 * 1)(0)

    res = SqlCertFanoutResult()
    rc = lib.sqlcert_eval_join_fanout_i64(
        f_null, f_keys, f_mult, f_meas, nf, d_null, d_keys, d_mult, nd, ctypes.byref(res)
    )
    if rc != 0:
        raise RuntimeError(f"sqlcert_eval_join_fanout_i64 rc={rc}")
    return {
        "base_sum": int(res.base_sum),
        "inner_join_sum": int(res.inner_join_sum),
        "left_join_sum": int(res.left_join_sum),
        "semijoin_sum": int(res.semijoin_sum),
        "left_preagg_sum": int(res.left_preagg_sum),
        "max_join_mult": int(res.max_join_mult),
        "fanout_detected": bool(res.fanout_detected),
        "used_avx512": bool(res.used_avx512),
    }


def native_eval_two_hop_fanout(
    facts: list[dict[str, Any]],
    dims1: list[dict[str, Any]],
    dims2: list[dict[str, Any]],
) -> dict[str, Any]:
    lib = get_native_lib()
    nf, n1, n2 = len(facts), len(dims1), len(dims2)
    f_null = (ctypes.c_uint8 * max(nf, 1))(*(1 if f["join_key"] is None else 0 for f in facts)) if nf else (ctypes.c_uint8 * 1)(0)
    f_keys = (ctypes.c_int64 * max(nf, 1))(*(0 if f["join_key"] is None else int(f["join_key"]) for f in facts)) if nf else (ctypes.c_int64 * 1)(0)
    f_mult = (ctypes.c_uint64 * max(nf, 1))(*(int(f["mult"]) for f in facts)) if nf else (ctypes.c_uint64 * 1)(0)
    f_meas = (ctypes.c_uint64 * max(nf, 1))(*(int(f["measure"]) for f in facts)) if nf else (ctypes.c_uint64 * 1)(0)

    d1_null = (ctypes.c_uint8 * max(n1, 1))(*(1 if d["join_key"] is None else 0 for d in dims1)) if n1 else (ctypes.c_uint8 * 1)(0)
    d1_keys = (ctypes.c_int64 * max(n1, 1))(*(0 if d["join_key"] is None else int(d["join_key"]) for d in dims1)) if n1 else (ctypes.c_int64 * 1)(0)
    d1_nnull = (ctypes.c_uint8 * max(n1, 1))(*(1 if d["next_key"] is None else 0 for d in dims1)) if n1 else (ctypes.c_uint8 * 1)(0)
    d1_nkeys = (ctypes.c_int64 * max(n1, 1))(*(0 if d["next_key"] is None else int(d["next_key"]) for d in dims1)) if n1 else (ctypes.c_int64 * 1)(0)
    d1_mult = (ctypes.c_uint64 * max(n1, 1))(*(int(d["mult"]) for d in dims1)) if n1 else (ctypes.c_uint64 * 1)(0)

    d2_null = (ctypes.c_uint8 * max(n2, 1))(*(1 if d["join_key"] is None else 0 for d in dims2)) if n2 else (ctypes.c_uint8 * 1)(0)
    d2_keys = (ctypes.c_int64 * max(n2, 1))(*(0 if d["join_key"] is None else int(d["join_key"]) for d in dims2)) if n2 else (ctypes.c_int64 * 1)(0)
    d2_mult = (ctypes.c_uint64 * max(n2, 1))(*(int(d["mult"]) for d in dims2)) if n2 else (ctypes.c_uint64 * 1)(0)

    res = SqlCertTwoHopResult()
    rc = lib.sqlcert_eval_two_hop_fanout_i64(
        f_null, f_keys, f_mult, f_meas, nf,
        d1_null, d1_keys, d1_nnull, d1_nkeys, d1_mult, n1,
        d2_null, d2_keys, d2_mult, n2,
        ctypes.byref(res),
    )
    if rc != 0:
        raise RuntimeError(f"sqlcert_eval_two_hop_fanout_i64 rc={rc}")
    return {
        "base_sum": int(res.base_sum),
        "hop1_sum": int(res.hop1_sum),
        "hop2_sum": int(res.hop2_sum),
        "fanout_detected": bool(res.fanout_detected),
    }


def native_eval_left_pushdown(
    mode: int, s_vals: list[int], on_matched: bool, target: int
) -> dict[str, Any]:
    lib = get_native_lib()
    n = len(s_vals)
    arr = (ctypes.c_int64 * max(n, 1))(*s_vals) if n else (ctypes.c_int64 * 1)(0)
    res = SqlCertLeftPushdownResult()
    rc = lib.sqlcert_eval_left_pushdown(
        int(mode), arr, n, 1 if on_matched else 0, int(target), ctypes.byref(res)
    )
    if rc != 0:
        raise RuntimeError(f"sqlcert_eval_left_pushdown rc={rc}")
    return {
        "where_count": int(res.where_count),
        "on_push_count": int(res.on_push_count),
        "pushdown_exact": bool(res.pushdown_exact),
    }


def native_eval_not_in(probe: int | None, subquery_vals: list[int | None]) -> dict[str, Any]:
    lib = get_native_lib()
    n = len(subquery_vals)
    s_null = (ctypes.c_uint8 * max(n, 1))(*(1 if y is None else 0 for y in subquery_vals)) if n else (ctypes.c_uint8 * 1)(0)
    s_vals = (ctypes.c_int64 * max(n, 1))(*(0 if y is None else int(y) for y in subquery_vals)) if n else (ctypes.c_int64 * 1)(0)
    res = SqlCertNotInResult()
    rc = lib.sqlcert_eval_not_in_vs_not_exists(
        1 if probe is None else 0,
        0 if probe is None else int(probe),
        s_null,
        s_vals,
        n,
        ctypes.byref(res),
    )
    if rc != 0:
        raise RuntimeError(f"sqlcert_eval_not_in_vs_not_exists rc={rc}")
    return {
        "not_in_tag": int(res.not_in_tag),
        "not_in_ind3": int(res.not_in_ind3),
        "not_exists_tag": int(res.not_exists_tag),
        "not_exists_ind3": int(res.not_exists_ind3),
        "ind3_equal": bool(res.ind3_equal),
    }


def native_eval_count_star_vs_col(col_vals: list[int | None]) -> dict[str, Any]:
    lib = get_native_lib()
    n = len(col_vals)
    arr = (ctypes.c_uint8 * max(n, 1))(*(1 if v is None else 0 for v in col_vals)) if n else (ctypes.c_uint8 * 1)(0)
    res = SqlCertCountResult()
    rc = lib.sqlcert_eval_count_star_vs_col(arr, n, ctypes.byref(res))
    if rc != 0:
        raise RuntimeError(f"sqlcert_eval_count_star_vs_col rc={rc}")
    return {
        "count_star": int(res.count_star),
        "count_col": int(res.count_col),
        "counts_equal": bool(res.counts_equal),
    }


def native_eval_avg_decomp(s1: int, n1: int, s2: int, n2: int) -> dict[str, Any]:
    lib = get_native_lib()
    res = SqlCertAvgDecompResult()
    rc = lib.sqlcert_eval_avg_decomp_i64(int(s1), int(n1), int(s2), int(n2), ctypes.byref(res))
    if rc != 0:
        raise RuntimeError(f"sqlcert_eval_avg_decomp_i64 rc={rc}")
    return {
        "true_cross": int(res.true_cross),
        "avg_of_avg_cross": int(res.avg_of_avg_cross),
        "avg_of_avg_exact": bool(res.avg_of_avg_exact),
    }


def native_eval_order_limit(rows: list[list[int]], limit: int) -> dict[str, Any]:
    lib = get_native_lib()
    n = len(rows)
    keys = (ctypes.c_uint64 * max(n, 1))(*(int(r[0]) for r in rows)) if n else (ctypes.c_uint64 * 1)(0)
    ids = (ctypes.c_uint64 * max(n, 1))(*(int(r[1]) for r in rows)) if n else (ctypes.c_uint64 * 1)(0)
    cap = max(min(n, limit), 1)
    out_k = (ctypes.c_uint64 * cap)()
    out_i = (ctypes.c_uint64 * cap)()
    out_len = ctypes.c_size_t(0)
    out_uniq = ctypes.c_int32(0)
    rc = lib.sqlcert_eval_order_limit_u64(
        keys, ids, n, limit, out_k, out_i, ctypes.byref(out_len), ctypes.byref(out_uniq)
    )
    if rc != 0:
        raise RuntimeError(f"sqlcert_eval_order_limit_u64 rc={rc}")
    k_len = int(out_len.value)
    return {
        "unique_keys": bool(out_uniq.value),
        "top_rows": [[int(out_k[i]), int(out_i[i])] for i in range(k_len)],
    }
