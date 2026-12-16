/-
  Negative Control 03 (MUST FAIL KERNEL ELABORATION, rc = 1):
  Claiming NOT IN with a NULL entry equals NOT EXISTS (BUG3).
-/

import NullAndJoinRewrites

open SQLCert

theorem neg_03_not_in_with_null_claims_not_exists :
    Val3.ind3 (sqlNotIn (some (1 : Nat)) [some 0, none]) =
    Val3.ind3 (sqlNotExists (some (1 : Nat)) [some 0, none]) := by
  decide
