/-
  Negative Control 02 (MUST FAIL KERNEL ELABORATION, rc = 1):
  Claiming strict WHERE S.x = 5 pushdown into LEFT JOIN ON preserves unmatched rows (BUG2).
-/

import NullAndJoinRewrites

open SQLCert

theorem neg_02_left_join_strict_where_pushdown :
    leftJoinWhereMult ([] : List Nat) (fun _ => 1) (fun _ => Val3.fls)
      (fun o => Val3.eqOpt o (some 5)) =
    leftJoinOnPushMult ([] : List Nat) (fun _ => 1) (fun _ => Val3.fls)
      (fun o => Val3.eqOpt o (some 5)) := by
  decide
