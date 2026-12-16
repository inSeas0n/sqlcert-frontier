/-
  Negative Control 08 (MUST FAIL KERNEL ELABORATION, rc = 1):
  Claiming ORDER BY key LIMIT 1 is identical across tie permutations without a unique key.
-/

import EqSatAIAndAggOrder

open SQLCert

theorem neg_08_order_limit_without_unique_tiebreaker :
    ([(1, 10), (1, 20)] : List (Nat × Nat)).take 1 =
    ([(1, 20), (1, 10)] : List (Nat × Nat)).take 1 := by
  decide
