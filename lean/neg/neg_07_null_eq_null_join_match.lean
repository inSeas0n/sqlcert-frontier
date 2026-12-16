/-
  Negative Control 07 (MUST FAIL KERNEL ELABORATION, rc = 1):
  Claiming NULL = NULL evaluates to TRUE (indicator 1) in an equi-join.
-/

import NullAndJoinRewrites

open SQLCert

theorem neg_07_null_eq_null_join_match :
    Val3.ind3 (Val3.eqOpt (none : Option Nat) none) = 1 := by
  decide
