/-
  Negative Control 06 (MUST FAIL KERNEL ELABORATION, rc = 1):
  Claiming COUNT(*) equals COUNT(col) when col contains NULL.
-/

import NullAndJoinRewrites

open SQLCert

theorem neg_06_count_star_eq_nullable_count_col :
    countStar [some (1 : Nat), none, some 3] =
    countCol [some (1 : Nat), none, some 3] := by
  decide
