"""SQLCert Z3 Symbolic Verification Suite (SC1-SC5, BUG1-BUG5, Bounded-Complete Synthesis).

Verifies every core algebraic law of SQLCert in Z3 (QF_LIA / QF_NRA / UF):
  - Anti-vacuity SAT checks on every law's preconditions
  - UNSAT checks on every law's negation (unknown fails closed)
  - Concrete SAT bug witnesses for BUG1-BUG5
  - SQLution-style bounded-summation counterexample synthesis & equivalence proofs

Strictly CPU-only (0 B GPU).
"""

from __future__ import annotations

import argparse
import json
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

import z3


@dataclass(frozen=True)
class CheckResult:
    check_id: str
    kind: str
    expected: str
    actual: str
    passed: bool
    witness: dict[str, Any] | None = None


def _squash(x: z3.ArithRef) -> z3.ArithRef:
    return z3.If(x > 0, z3.IntVal(1), z3.IntVal(0))


def _left_mult(mu: z3.ArithRef) -> z3.ArithRef:
    return z3.If(mu == 0, z3.IntVal(1), mu)


def _ind3(v: z3.ArithRef) -> z3.ArithRef:
    """Kleene 3VL Iverson indicator: 0=FALSE, 1=TRUE, 2=UNKNOWN -> {0,1}."""
    return z3.If(v == 1, z3.IntVal(1), z3.IntVal(0))


def _k_not(v: z3.ArithRef) -> z3.ArithRef:
    return z3.If(v == 0, z3.IntVal(1), z3.If(v == 1, z3.IntVal(0), z3.IntVal(2)))


def _k_and(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    return z3.If(
        z3.Or(a == 0, b == 0),
        z3.IntVal(0),
        z3.If(z3.And(a == 1, b == 1), z3.IntVal(1), z3.IntVal(2)),
    )


def _eq_opt(
    a_null: z3.BoolRef, a_val: z3.ArithRef, b_null: z3.BoolRef, b_val: z3.ArithRef
) -> z3.ArithRef:
    return z3.If(
        z3.Or(a_null, b_null),
        z3.IntVal(2),
        z3.If(a_val == b_val, z3.IntVal(1), z3.IntVal(0)),
    )


def _check_expect(
    check_id: str,
    kind: str,
    constraints: list[z3.BoolRef],
    expected: str,
    extract_vars: list[z3.ExprRef] | None = None,
) -> CheckResult:
    solver = z3.Solver()
    solver.set("timeout", 10000)
    solver.add(constraints)
    res = solver.check()
    actual = str(res)
    # Fail closed on unknown
    if res == z3.unknown:
        return CheckResult(check_id, kind, expected, "unknown", False, None)
    passed = actual == expected
    witness: dict[str, Any] | None = None
    if res == z3.sat and extract_vars:
        m = solver.model()
        witness = {str(v): str(m.eval(v, model_completion=True)) for v in extract_vars}
    return CheckResult(check_id, kind, expected, actual, passed, witness)


def run_all_checks() -> list[CheckResult]:
    results: list[CheckResult] = []

    # ------------------------------------------------------------------
    # SC1: Exact Grain Preservation (INNER JOIN & LEFT JOIN) + BUG1
    # ------------------------------------------------------------------
    m1, m2, mu1, mu2 = z3.Ints("m1 m2 mu1 mu2")
    sc1_pre = [m1 > 0, m2 > 0, mu1 == 1, mu2 == 1]
    sc1_concl = mu1 * m1 + mu2 * m2 == m1 + m2
    results.append(_check_expect("SC1_inner_antivac", "anti_vacuity", sc1_pre, "sat", [m1, m2, mu1, mu2]))
    results.append(_check_expect("SC1_inner_unsat", "law_proof", sc1_pre + [z3.Not(sc1_concl)], "unsat"))

    sc1_left_pre = [m1 > 0, m2 > 0, mu1 >= 0, mu1 <= 1, mu2 >= 0, mu2 <= 1]
    sc1_left_concl = _left_mult(mu1) * m1 + _left_mult(mu2) * m2 == m1 + m2
    results.append(
        _check_expect("SC1_left_antivac", "anti_vacuity", sc1_left_pre, "sat", [m1, m2, mu1, mu2])
    )
    results.append(
        _check_expect("SC1_left_unsat", "law_proof", sc1_left_pre + [z3.Not(sc1_left_concl)], "unsat")
    )

    # BUG1: Concrete fan-out witness & universal inflation lower bound
    joined_sum = mu1 * m1 + mu2 * m2
    base_sum = m1 + m2
    results.append(
        _check_expect(
            "BUG1_fanout_witness",
            "bug_witness",
            [m1 == 13, m2 == 5, mu1 == 15, mu2 == 16, joined_sum != base_sum, joined_sum == 275, base_sum == 18],
            "sat",
            [m1, m2, mu1, mu2],
        )
    )
    bug1_lb_pre = [m1 > 0, m2 > 0, mu1 >= 2, mu2 >= 1]
    bug1_lb_concl = z3.And(joined_sum >= base_sum + (mu1 - 1) * m1, joined_sum > base_sum)
    results.append(
        _check_expect("BUG1_inflation_lb_unsat", "law_proof", bug1_lb_pre + [z3.Not(bug1_lb_concl)], "unsat")
    )

    # ------------------------------------------------------------------
    # SC2: Semi-Join / Pre-Aggregation Squash Repair (INNER & LEFT)
    # ------------------------------------------------------------------
    sc2_pre = [m1 > 0, m2 > 0, mu1 >= 1, mu2 >= 1]
    sc2_concl = _squash(mu1) * m1 + _squash(mu2) * m2 == m1 + m2
    results.append(_check_expect("SC2_semijoin_antivac", "anti_vacuity", sc2_pre, "sat", [m1, m2, mu1, mu2]))
    results.append(_check_expect("SC2_semijoin_unsat", "law_proof", sc2_pre + [z3.Not(sc2_concl)], "unsat"))

    sc2_left_pre = [m1 > 0, m2 > 0, mu1 >= 0, mu2 >= 0]
    sc2_left_concl = _left_mult(_squash(mu1)) * m1 + _left_mult(_squash(mu2)) * m2 == m1 + m2
    results.append(
        _check_expect("SC2_left_preagg_antivac", "anti_vacuity", sc2_left_pre, "sat", [m1, m2, mu1, mu2])
    )
    results.append(
        _check_expect("SC2_left_preagg_unsat", "law_proof", sc2_left_pre + [z3.Not(sc2_left_concl)], "unsat")
    )

    # ------------------------------------------------------------------
    # SC3 & BUG2: LEFT JOIN Predicate Pushdown under Kleene 3VL
    # ------------------------------------------------------------------
    match_s, p_s, p_null = z3.Ints("match_s p_s p_null")
    valid_3vl = [
        z3.Or(match_s == 0, match_s == 1),
        z3.Or(p_s == 0, p_s == 1, p_s == 2),
        z3.Or(p_null == 0, p_null == 1, p_null == 2),
    ]
    out_where = z3.If(match_s == 1, _ind3(p_s), _ind3(p_null))
    # Pushing into ON: if match_s == 1 and p_s == 1, matched row emitted (1); else unmatched -> NULL-padded row (1)
    out_on = z3.IntVal(1)
    sc3_pre = valid_3vl + [p_null == 1, z3.Implies(match_s == 1, p_s == 1)]
    results.append(_check_expect("SC3_left_pushdown_antivac", "anti_vacuity", sc3_pre, "sat", [match_s, p_s, p_null]))
    results.append(
        _check_expect("SC3_left_pushdown_unsat", "law_proof", sc3_pre + [out_where != out_on], "unsat")
    )

    # BUG2: Strict WHERE S.x = 5 evaluates to UNKNOWN (2) on NULL-padded row -> drops row (0 != 1)
    results.append(
        _check_expect(
            "BUG2_left_strict_where_witness",
            "bug_witness",
            valid_3vl + [match_s == 0, p_null == 2, out_where == 0, out_on == 1, out_where != out_on],
            "sat",
            [match_s, p_null],
        )
    )

    # ------------------------------------------------------------------
    # BUG3 & SC3b: NOT IN vs NOT EXISTS iff NOT NULL
    # ------------------------------------------------------------------
    x_v, y1_v, y2_v = z3.Ints("x_v y1_v y2_v")
    x_null, y1_null, y2_null = z3.Bools("x_null y1_null y2_null")
    eq1 = _eq_opt(x_null, x_v, y1_null, y1_v)
    eq2 = _eq_opt(x_null, x_v, y2_null, y2_v)
    not_in_3vl = _k_and(_k_not(eq1), _k_not(eq2))
    not_exists_3vl = z3.If(z3.Or(eq1 == 1, eq2 == 1), z3.IntVal(0), z3.IntVal(1))

    sc3b_pre = [z3.Not(x_null), z3.Not(y1_null), z3.Not(y2_null)]
    results.append(
        _check_expect("SC3b_not_in_not_null_antivac", "anti_vacuity", sc3b_pre, "sat", [x_v, y1_v, y2_v])
    )
    results.append(
        _check_expect(
            "SC3b_not_in_not_null_unsat",
            "law_proof",
            sc3b_pre + [_ind3(not_in_3vl) != _ind3(not_exists_3vl)],
            "unsat",
        )
    )
    results.append(
        _check_expect(
            "BUG3_not_in_null_poison_witness",
            "bug_witness",
            [
                z3.Not(x_null),
                x_v == 1,
                z3.Not(y1_null),
                y1_v == 0,
                y2_null,
                not_in_3vl == 2,
                _ind3(not_in_3vl) == 0,
                _ind3(not_exists_3vl) == 1,
            ],
            "sat",
            [x_v, y1_v, y2_null],
        )
    )

    # ------------------------------------------------------------------
    # SC4 & BUG4: DISTINCT Elimination Under Superkey FD
    # ------------------------------------------------------------------
    r_mult = z3.Int("r_mult")
    sc4_pre = [r_mult >= 0, r_mult <= 1]
    results.append(_check_expect("SC4_distinct_key_antivac", "anti_vacuity", sc4_pre, "sat", [r_mult]))
    results.append(
        _check_expect("SC4_distinct_key_unsat", "law_proof", sc4_pre + [r_mult != _squash(r_mult)], "unsat")
    )
    results.append(
        _check_expect(
            "BUG4_distinct_bag_witness",
            "bug_witness",
            [r_mult == 2, _squash(r_mult) == 1, r_mult != _squash(r_mult)],
            "sat",
            [r_mult],
        )
    )

    # ------------------------------------------------------------------
    # SC5 / SC5b & BUG5: Exact (SUM, COUNT) Decomposition vs AVG(AVG)
    # ------------------------------------------------------------------
    s1, n1, s2, n2 = z3.Reals("s1 n1 s2 n2")
    sc5_dom = [n1 > 0, n2 > 0]
    true_avg = (s1 + s2) / (n1 + n2)
    avg_of_avg = (s1 / n1 + s2 / n2) / 2
    # Exact iff in QF_NRA
    sc5_iff = (true_avg == avg_of_avg) == z3.Or(n1 == n2, s1 * n2 == s2 * n1)
    results.append(_check_expect("SC5_avg_iff_antivac", "anti_vacuity", sc5_dom, "sat", [s1, n1, s2, n2]))
    results.append(_check_expect("SC5_avg_iff_unsat", "law_proof", sc5_dom + [z3.Not(sc5_iff)], "unsat"))
    results.append(
        _check_expect(
            "BUG5_avg_of_avg_drift_witness",
            "bug_witness",
            [
                s1 == 0,
                n1 == 2,
                s2 == z3.Q(7, 2),
                n2 == z3.Q(3, 2),
                true_avg == 1,
                avg_of_avg == z3.Q(7, 6),
                true_avg != avg_of_avg,
            ],
            "sat",
            [s1, n1, s2, n2],
        )
    )

    # ------------------------------------------------------------------
    # SC6: COUNT(*) vs COUNT(col) iff NOT NULL
    # ------------------------------------------------------------------
    c_null_1, c_null_2, c_null_3 = z3.Bools("c_null_1 c_null_2 c_null_3")
    cnt_star = z3.IntVal(3)
    cnt_col = (
        z3.If(c_null_1, 0, 1) + z3.If(c_null_2, 0, 1) + z3.If(c_null_3, 0, 1)
    )
    all_nn = z3.And(z3.Not(c_null_1), z3.Not(c_null_2), z3.Not(c_null_3))
    results.append(_check_expect("SC6_count_iff_antivac", "anti_vacuity", [all_nn], "sat", [c_null_1]))
    results.append(
        _check_expect("SC6_count_iff_unsat", "law_proof", [(cnt_star == cnt_col) != all_nn], "unsat")
    )

    # ------------------------------------------------------------------
    # SC7: Transitive 2-Hop Fan-Out Product (ATK-12)
    # ------------------------------------------------------------------
    mu_s, mu_t, meas = z3.Ints("mu_s mu_t meas")
    sc7_pre = [mu_s >= 1, mu_t >= 2, meas > 0]
    results.append(_check_expect("SC7_two_hop_antivac", "anti_vacuity", sc7_pre, "sat", [mu_s, mu_t, meas]))
    results.append(
        _check_expect(
            "SC7_two_hop_inflation_unsat",
            "law_proof",
            sc7_pre + [z3.Not(z3.And(mu_s * mu_t >= 2, mu_s * mu_t * meas > meas))],
            "unsat",
        )
    )

    # ------------------------------------------------------------------
    # SC8: SQLution Bounded-Complete Counterexample Synthesis (K=3 tuples)
    # ------------------------------------------------------------------
    # Synthesize a minimal finite database witnessing bag UNION ALL != set UNION
    r_b = [z3.Int(f"rb_{i}") for i in range(3)]
    s_b = [z3.Int(f"sb_{i}") for i in range(3)]
    dom_b = [z3.And(x >= 0, x <= 2) for x in r_b + s_b]
    # Prove UNION ALL commutativity is UNSAT on divergence (equivalent)
    comm_diff = z3.Or(*[r_b[i] + s_b[i] != s_b[i] + r_b[i] for i in range(3)])
    results.append(
        _check_expect("SC8_bounded_union_all_comm_unsat", "bounded_equiv", dom_b + [comm_diff], "unsat")
    )
    # Synthesize counterexample for UNION ALL vs UNION (SAT)
    union_diff = z3.Or(*[r_b[i] + s_b[i] != _squash(r_b[i] + s_b[i]) for i in range(3)])
    results.append(
        _check_expect(
            "SC8_bounded_union_vs_union_all_cex",
            "bounded_cex",
            dom_b + [union_diff],
            "sat",
            r_b + s_b,
        )
    )
    # Synthesize counterexample for NULL = NULL join match vs SQL 3VL (SAT)
    # Suppose R has 1 row with NULL key and S has 1 row with NULL key; buggy matcher gives 1, SQL 3VL gives 0
    k_r_null, k_s_null = z3.Bools("k_r_null k_s_null")
    k_r_val, k_s_val = z3.Ints("k_r_val k_s_val")
    sql_join_match = _ind3(_eq_opt(k_r_null, k_r_val, k_s_null, k_s_val))
    buggy_null_match = z3.If(
        z3.And(k_r_null, k_s_null),
        z3.IntVal(1),
        z3.If(z3.And(z3.Not(k_r_null), z3.Not(k_s_null), k_r_val == k_s_val), z3.IntVal(1), z3.IntVal(0)),
    )
    results.append(
        _check_expect(
            "SC8_null_eq_null_cex",
            "bounded_cex",
            [sql_join_match != buggy_null_match],
            "sat",
            [k_r_null, k_s_null],
        )
    )

    return results


def main() -> int:
    parser = argparse.ArgumentParser(description="Run SQLCert Z3 symbolic verification suite.")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON receipt path.")
    args = parser.parse_args()

    results = run_all_checks()
    passed = sum(1 for r in results if r.passed)
    total = len(results)
    payload = {
        "z3_version": z3.get_version_string(),
        "passed": passed,
        "total": total,
        "all_passed": passed == total,
        "checks": [asdict(r) for r in results],
    }

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")

    for r in results:
        status = "PASS" if r.passed else "FAIL"
        extra = f" witness={r.witness}" if r.witness else ""
        print(f"[{status}] {r.check_id} ({r.kind}): expected={r.expected} actual={r.actual}{extra}")
    print(f"Z3 summary: {passed}/{total} passed (z3 {z3.get_version_string()})")
    return 0 if passed == total else 1


if __name__ == "__main__":
    raise SystemExit(main())
